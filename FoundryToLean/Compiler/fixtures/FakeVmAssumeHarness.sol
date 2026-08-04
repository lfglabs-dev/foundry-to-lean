// SPDX-License-Identifier: MIT
pragma solidity 0.8.33;

contract Vm {
    function assume(bool) external pure {}
}

contract FakeAssumeTarget {
    uint256 public count;

    function setZero(uint256) external {
        count = 0;
    }
}

contract FakeAssumeHarness {
    Vm internal vm = new Vm();
    FakeAssumeTarget public target = new FakeAssumeTarget();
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

    function invariant_fake_assume() public {
        vm.assume(target.count() <= 10);
    }
}
