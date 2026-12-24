import V198CouplingBase
set_option maxRecDepth 1000000
namespace V198Coupling
open V197WallLap
theorem coupling_13 : checkChunk (writeState 13) (coupledState 13) 100000 10000 = true := by decide +kernel
end V198Coupling
