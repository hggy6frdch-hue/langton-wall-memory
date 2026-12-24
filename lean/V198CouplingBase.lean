import V197WallLap
set_option maxRecDepth 1000000
namespace V198Coupling
open V69TrackA V197WallLap
def slotY : Nat -> Int | 0 => -31 | 1 => -7 | 2 => 17 | _ => 41
def slotWrite (i : Nat) : List Cell := [(-77, slotY i), (-76, slotY i), (-77, slotY i + 1)]
def slotDiff (i : Nat) : List Cell := [(-76, slotY i + 2), (-75, slotY i + 1), (-75, slotY i + 2)]
def patternCells (f : Nat -> List Cell) (p : Nat) : List Cell :=
  (List.range 4).filter (fun i => p.testBit i) |>.flatMap f
def writeState (p : Nat) : MState :=
  ⟨state10.x, state10.y, state10.dir, state10.mask ^^^ maskOfCells (patternCells slotWrite p)⟩
def coupledState (p : Nat) : MState :=
  ⟨state11.x, state11.y, state11.dir, state11.mask ^^^ maskOfCells (patternCells slotDiff p)⟩
end V198Coupling
