// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

use crate::UnixEndpoint;
use anyhow::ensure;
use net_backend::resolve::ResolveEndpointParams;
use net_backend::resolve::ResolvedEndpoint;
use net_backend_resources::unix::UnixHandle;
use vm_resource::ResolveResource;
use vm_resource::declare_static_resolver;
use vm_resource::kind::NetEndpointHandleKind;

/// Resolves a `UnixHandle` to the endpoint it names.
pub struct UnixResolver;

declare_static_resolver! {
    UnixResolver,
    (NetEndpointHandleKind, UnixHandle),
}

impl ResolveResource<NetEndpointHandleKind, UnixHandle> for UnixResolver {
    type Output = ResolvedEndpoint;
    type Error = anyhow::Error;

    fn resolve(
        &self,
        resource: UnixHandle,
        input: ResolveEndpointParams,
    ) -> Result<Self::Output, Self::Error> {
        ensure!(
            !resource.path.is_empty(),
            "the unix backend needs a socket path"
        );
        Ok(UnixEndpoint::new(resource.path, input.mac_address.to_bytes()).into())
    }
}
