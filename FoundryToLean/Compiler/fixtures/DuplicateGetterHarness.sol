// SPDX-License-Identifier: MIT
pragma solidity 0.8.33;

contract FirstReadTarget {
    uint256 public count;

    function resetFirst(uint256) external {
        count = 0;
    }
}

contract SecondReadTarget {
    uint256 public count;

    function resetSecond(uint256) external {
        count = 0;
    }
}

contract DuplicateGetterHarness {
    FirstReadTarget public first = new FirstReadTarget();
    SecondReadTarget public second = new SecondReadTarget();
    address[] private _targetedContracts;

    function targetContract(address target_) internal {
        _targetedContracts.push(target_);
    }

    function targetContracts() public view returns (address[] memory) {
        return _targetedContracts;
    }

    function setUp() public {
        targetContract(address(first));
        targetContract(address(second));
    }

    function invariant_distinct_getters() public view {
        assert(first.count() == second.count());
    }
}
