// SPDX-License-Identifier: MIT
pragma solidity 0.8.33;

contract IncompleteSelectorTarget {
    uint256 public count;

    function setZero(uint256) external {
        count = 0;
    }

    function resetZero(uint256) external {
        count = 0;
    }
}

abstract contract IncompleteTargetSelectorHarness {
    struct FuzzSelector {
        address addr;
        bytes4[] selectors;
    }

    bool public IS_TEST = true;
    IncompleteSelectorTarget public target = new IncompleteSelectorTarget();
    address private _targetAddress;
    bytes4[] private _targetedSelectors;

    function targetSelector(FuzzSelector memory selection) internal {
        _targetAddress = selection.addr;
        delete _targetedSelectors;
        for (uint256 index = 0; index < selection.selectors.length; index++) {
            _targetedSelectors.push(selection.selectors[index]);
        }
    }

    function targetSelectors() public view returns (FuzzSelector[] memory result) {
        result = new FuzzSelector[](1);
        bytes4[] memory selectors = new bytes4[](_targetedSelectors.length);
        for (uint256 index = 0; index < _targetedSelectors.length; index++) {
            selectors[index] = _targetedSelectors[index];
        }
        result[0] = FuzzSelector({addr: _targetAddress, selectors: selectors});
    }

    function setUp() public {
        bytes4[] memory selectors = new bytes4[](2);
        selectors[0] = IncompleteSelectorTarget.setZero.selector;
        targetSelector(FuzzSelector({addr: address(target), selectors: selectors}));
    }

    function invariant_count() public view {
        assert(target.count() <= 10);
    }
}
