// SPDX-License-Identifier: MIT
pragma solidity 0.8.33;

contract SelectedTarget {
    function setZero(uint256) external {}
}

contract UnselectedTarget {
    uint256 public count;
}

contract UnselectedGetterHarness {
    SelectedTarget public selected = new SelectedTarget();
    UnselectedTarget public unselected = new UnselectedTarget();
    address[] private _targetedContracts;

    function targetContract(address target_) internal {
        _targetedContracts.push(target_);
    }

    function targetContracts() public view returns (address[] memory) {
        return _targetedContracts;
    }

    function setUp() public {
        targetContract(address(selected));
    }

    function invariant_unselected_getter() public view {
        assert(unselected.count() <= 10);
    }
}
