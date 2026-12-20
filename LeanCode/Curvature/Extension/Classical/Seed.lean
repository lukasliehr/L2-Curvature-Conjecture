import Curvature.Extension.Classical.Data
import Curvature.Extension.Classical.Annuli
import Curvature.Extension.Ball.Operator

/-!
# Free extensions of the ball data

Definition 42.2(1), `st:classical-extension:coupled`. The two fields
use the same ball extension and the same cutoff width at every order.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical

abbrev SeedValue := Pair Sym Sym

namespace Data

variable (d : Data) (c : Choices)

def qFree : X → Sym := Ball.extend c.width d.perturbation

def gFree (x : X) : Sym := eSym + d.qFree c x

def kFree : X → Sym := Ball.extend c.width d.k

def seed (x : X) : SeedValue := WithLp.toLp 2 (d.qFree c x, d.kFree c x)

@[simp] theorem seed_fst (x : X) : (d.seed c x).ofLp.1 = d.qFree c x := rfl
@[simp] theorem seed_snd (x : X) : (d.seed c x).ofLp.2 = d.kFree c x := rfl

theorem seed_eq (x : X) : (d.seed c x).ofLp = (d.gFree c x - eSym, d.kFree c x) := by
  simp [seed, gFree]

theorem free_agrees {x : X} (hx : x ∈ closedBall (0 : X) 1) :
    d.gFree c x = d.g x ∧ d.kFree c x = d.k x := by
  have hx' : ‖x‖ ≤ 1 := by simpa [mem_closedBall] using hx
  simp [gFree, qFree, kFree, Ball.extend, hx', perturbation]

end Data
end Curvature.Extension.Classical
