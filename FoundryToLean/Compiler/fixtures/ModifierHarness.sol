// SPDX-License-Identifier: MIT
pragma solidity 0.8.33;

contract ModifierTarget {
    uint256 public count;

    function setZero(uint256) external {
        count = 0;
    }
}

contract ModifierHarness {
    ModifierTarget public target = new ModifierTarget();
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

    modifier wrapped() {
        _;
    }

    function invariant_modifier() public view wrapped {
        assert(target.count() <= 10);
    }
}
