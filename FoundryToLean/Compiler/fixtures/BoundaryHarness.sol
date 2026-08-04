// SPDX-License-Identifier: MIT
pragma solidity 0.8.33;

interface Vm {
    function assume(bool condition) external;
}

contract BoundaryTarget {
    uint256 public count;

    function setZero(uint256) external {
        count = 0;
    }

    function resetZero(uint256) external {
        count = 0;
    }
}

contract BoundaryHarness {
    Vm private constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    BoundaryTarget public target;
    address[] private _targetedContracts;

    constructor() {
        target = new BoundaryTarget();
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

    function invariant_assume_and_return() public returns (bool) {
        vm.assume(target.count() <= 10);
        require(target.count() <= 10, "count exceeds ten");
        return false;
    }
}
