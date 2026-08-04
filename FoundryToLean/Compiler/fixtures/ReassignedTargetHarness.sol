// SPDX-License-Identifier: MIT
pragma solidity 0.8.33;

contract ReassignedTarget {
    uint256 public count;

    function setZero(uint256) external {
        count = 0;
    }
}

contract ReassignedTargetHarness {
    address[] private registered;
    ReassignedTarget public target;

    constructor() {
        target = new ReassignedTarget();
    }

    function targetContract(address targetAddress) internal {
        registered.push(targetAddress);
    }

    function setUp() public {
        targetContract(address(target));
        target = new ReassignedTarget();
    }

    function invariant_countIsZero() external view {
        assert(target.count() == 0);
    }
}
