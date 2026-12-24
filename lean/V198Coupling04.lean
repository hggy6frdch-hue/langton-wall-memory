import V198CouplingBase
set_option maxRecDepth 1000000
namespace V198Coupling
open V197WallLap
theorem coupling_4 : checkChunk (writeState 4) (coupledState 4) 100000 10000 = true := by decide +kernel
end V198Coupling
