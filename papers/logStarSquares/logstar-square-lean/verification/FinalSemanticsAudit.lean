import LogstarSquare.MainTheorem

/- Independent final-boundary audit. These commands inspect the actual
completed declarations rather than accepting a separate closure premise. -/

#check LogstarSquare.Compiler.logstar_square_exists
#check LogstarSquare.Compiler.even_temperature_logstar_square_exists
#check LogstarSquare.Compiler.every_producer_completes
#check LogstarSquare.Compiler.every_terminal_is_square
#check LogstarSquare.Compiler.every_producer_size_le
#check LogstarSquare.Compiler.strongSquareSystem_logstar_asymptotic

#print axioms LogstarSquare.Compiler.logstar_square_exists
#print axioms LogstarSquare.CurrentHistory.all_actual_histories
#print axioms LogstarSquare.Compiler.selected_producer_destination
#print axioms LogstarSquare.CompletionFromTarget.complete_inside_target
#print axioms LogstarSquare.Producible.stable
#print axioms LogstarSquare.Compiler.strongSquareSystem_logstar_asymptotic
