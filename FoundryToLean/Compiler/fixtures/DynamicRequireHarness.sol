// SPDX-License-Identifier: MIT
pragma solidity 0.8.33;

contract RequireTarget {
    uint256 public count;

    function setZero(uint256) external {
        count = 0;
    }
}

contract RequireHarness {
    RequireTarget public target = new RequireTarget();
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

    function dynamicMessage() internal pure returns (string memory) {
        return "count exceeds ten";
    }

    function invariant_dynamic_require_message() public view {
        require(target.count() <= 10, dynamicMessage());
    }
}
