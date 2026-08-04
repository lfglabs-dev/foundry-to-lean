// SPDX-License-Identifier: MIT
pragma solidity 0.8.33;

contract Target {
    uint256 public count;

    function setZero(uint256) external {
        count = 0;
    }

    function resetZero(uint256) external {
        count = 0;
    }
}

contract Harness {
    bool public IS_TEST = true;
    Target public target;
    address[] private _targetedContracts;

    constructor() {
        target = new Target();
    }

    function targetContract(address target_) internal {
        _targetedContracts.push(target_);
    }

    function targetContracts() public view returns (address[] memory) {
        return _targetedContracts;
    }

    function setUp() public {
        targetContract(address(target));
    }

    function setZero(uint256 value) public {
        target.setZero(value);
    }

    function resetZero(uint256 value) public {
        target.resetZero(value);
    }

    function test_fixture() public view {
        assert(target.count() <= 10);
    }

    function invariant_count() public view {
        assert(target.count() <= 10);
    }
}
