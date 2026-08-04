// SPDX-License-Identifier: MIT
pragma solidity 0.8.33;

contract FirstTarget {
    function setZero(uint256) external {}
}

contract SecondTarget {
    function setZero(uint256) external {}
}

contract DuplicateActionHarness {
    FirstTarget public first;
    SecondTarget public second;
    address[] private _targetedContracts;

    constructor() {
        first = new FirstTarget();
        second = new SecondTarget();
    }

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

    function invariant_true() public pure {
        assert(true);
    }
}
