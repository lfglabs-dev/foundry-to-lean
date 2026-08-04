// SPDX-License-Identifier: MIT
pragma solidity 0.8.33;

/// @notice Minimal fixed-configuration exact-in ReClamm quote harness.
contract ReClammExactInHandler {
    uint256 internal constant BALANCE_A = 1_000;
    uint256 internal constant BALANCE_B = 1_000;
    uint256 internal constant VIRTUAL_BALANCE_A = 1_000;
    uint256 internal constant VIRTUAL_BALANCE_B = 1_000;
    uint256 internal constant MAX_AMOUNT_IN = 1_000;

    uint256 public beforeProduct =
        (BALANCE_A + VIRTUAL_BALANCE_A) * (BALANCE_B + VIRTUAL_BALANCE_B);
    uint256 public afterProduct = beforeProduct;

    /// @notice Quote one exact-in A -> B swap, rounding amountOut down.
    function swapExactIn(uint256 rawAmountIn) external {
        uint256 amountIn = rawAmountIn % (MAX_AMOUNT_IN + 1);
        uint256 totalBalanceA = BALANCE_A + VIRTUAL_BALANCE_A;
        uint256 totalBalanceB = BALANCE_B + VIRTUAL_BALANCE_B;
        uint256 amountOut = totalBalanceB * amountIn / (totalBalanceA + amountIn);

        beforeProduct = totalBalanceA * totalBalanceB;
        afterProduct = (totalBalanceA + amountIn) * (totalBalanceB - amountOut);
    }
}

/// @notice Foundry invariant fixture with a statically discoverable target.
contract ReClammInvariant {
    bool public IS_TEST = true;

    ReClammExactInHandler public handler;
    address[] internal targetedContracts;

    constructor() {
        handler = new ReClammExactInHandler();
    }

    function targetContract(address target) internal {
        targetedContracts.push(target);
    }

    function targetContracts() public view returns (address[] memory) {
        return targetedContracts;
    }

    function setUp() public {
        targetContract(address(handler));
    }

    function invariant_productDoesNotDecrease() public view {
        assert(handler.afterProduct() >= handler.beforeProduct());
    }
}
