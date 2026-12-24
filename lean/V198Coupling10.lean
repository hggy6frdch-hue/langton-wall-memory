import V198CouplingBase
set_option maxRecDepth 1000000
namespace V198Coupling
open V197WallLap
theorem coupling_10 : checkChunk (writeState 10) (coupledState 10) 100000 10000 = true := by decide +kernel
end V198Coupling
