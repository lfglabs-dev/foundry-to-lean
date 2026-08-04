// SPDX-License-Identifier: MIT
pragma solidity 0.8.33;

contract ConditionalTarget {
    uint256 public count;

    function setZero(uint256) external {
        count = 0;
    }
}

contract ConditionalTargetHarness {
    bool public IS_TEST = true;
    ConditionalTarget public target = new ConditionalTarget();
    address[] private _targetedContracts;

    function targetContract(address target_) internal {
        _targetedContracts.push(target_);
    }

    function targetContracts() public view returns (address[] memory) {
        return _targetedContracts;
    }

    function setUp() public {
        if (block.timestamp > 0) {
            targetContract(address(target));
        }
    }

    function invariant_count() public view {
        assert(target.count() <= 10);
    }
}
