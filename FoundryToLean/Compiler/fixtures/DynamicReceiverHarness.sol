// SPDX-License-Identifier: MIT
pragma solidity 0.8.33;

contract DynamicTarget {
    uint256 public count;

    function setZero(uint256) external {
        count = 0;
    }
}

contract DynamicHarness {
    DynamicTarget public target = new DynamicTarget();
    address[] private _targetedContracts;

    function targetContract(address target_) internal {
        _targetedContracts.push(target_);
    }

    function targetContracts() public view returns (address[] memory) {
        return _targetedContracts;
    }

    function setUp() public {
        targetContract(address(target));
    }

    function resolveTarget() internal view returns (DynamicTarget) {
        return target;
    }

    function invariant_dynamic_receiver() public view {
        assert(resolveTarget().count() <= 10);
    }
}
