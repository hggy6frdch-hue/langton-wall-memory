import V198CouplingBase
set_option maxRecDepth 1000000
namespace V198Coupling
open V197WallLap
theorem coupling_7 : checkChunk (writeState 7) (coupledState 7) 100000 10000 = true := by decide +kernel
end V198Coupling
