import V198CouplingBase
set_option maxRecDepth 1000000
namespace V198Coupling
open V197WallLap
theorem coupling_5 : checkChunk (writeState 5) (coupledState 5) 100000 10000 = true := by decide +kernel
end V198Coupling
