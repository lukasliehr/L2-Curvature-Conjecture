import Curvature.Initial.BranchEnergy.Time

/-!
# Paths and a single resolvent correction

The time derivative is supplied as a continuous jet, not as the
derivative of a time-varying multiplier on a distribution space.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.BranchEnergy
open PlanarHeat (I measure l2 mem)
open ForcedStrip.Norms (Horizontal)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 480000

structure Path (r : ℝ) where
  val : ℝ → Strong
  dt : ℝ → Strong
  cont : ContinuousOn val (I r)
  jet : ContinuousOn dt (I r)
  has : ∀ t ∈ I r, HasDerivWithinAt val (dt t) (I r) t

namespace Path
variable {r : ℝ} (p q : Path r)

def add : Path r where
  val t := p.val t + q.val t
  dt t := p.dt t + q.dt t
  cont := p.cont.add q.cont
  jet := p.jet.add q.jet
  has t ht := (p.has t ht).add (q.has t ht)

def sub : Path r where
  val t := p.val t - q.val t
  dt t := p.dt t - q.dt t
  cont := p.cont.sub q.cont
  jet := p.jet.sub q.jet
  has t ht := (p.has t ht).sub (q.has t ht)

def resolve (i : Fin 2) : Path r where
  val := B i ∘ p.val
  dt := B i ∘ p.dt
  cont := (B i).continuous.comp_continuousOn p.cont
  jet := (B i).continuous.comp_continuousOn p.jet
  has t ht := ((B i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t (p.has t ht)

def correction (f : Fin 2 → Path r) := ((f 0).resolve 0).add ((f 1).resolve 1)

theorem correction_zero {f : Fin 2 → Path r} (hf : ∀ i, (f i).val (-2) = 0) :
    (correction f).val (-2) = 0 := by simp [correction,add,resolve,hf]

theorem low_cont (b : ℝ) (hb : b ≤ 3 := by norm_num) :
    ContinuousOn (down b hb ∘ p.val) (I r) := (down b hb).continuous.comp_continuousOn p.cont

theorem low_jet (b : ℝ) (hb : b ≤ 3 := by norm_num) :
    ContinuousOn (down b hb ∘ p.dt) (I r) := (down b hb).continuous.comp_continuousOn p.jet

def bulk (b : ℝ) (hb : b ≤ 3 := by norm_num) := l2 r (down b hb ∘ p.val)
def rate (b : ℝ) (hb : b ≤ 3 := by norm_num) := l2 r (down b hb ∘ p.dt)
def top (b : ℝ) (hb : b ≤ 3 := by norm_num) := PlanarHeat.sup r (down b hb ∘ p.val)
def Z := p.top (1/2) + p.rate (-1/2) + p.bulk 1

theorem bulk_nonneg (b : ℝ) (hb : b ≤ 3 := by norm_num) : 0 ≤ p.bulk b hb :=
  ENNReal.toReal_nonneg

theorem rate_nonneg (b : ℝ) (hb : b ≤ 3 := by norm_num) : 0 ≤ p.rate b hb :=
  ENNReal.toReal_nonneg

theorem le_top (b : ℝ) (hb : b ≤ 3 := by norm_num) {t : ℝ} (ht : t ∈ I r) :
    ‖down b hb (p.val t)‖ ≤ p.top b hb := le_sup (p.low_cont b hb) ht

theorem top_nonneg (hr : -2 ≤ r) (b : ℝ) (hb : b ≤ 3 := by norm_num) :
    0 ≤ p.top b hb := (norm_nonneg _).trans (p.le_top b hb (left_mem_Icc.mpr hr))

theorem Z_nonneg (hr : -2 ≤ r) : 0 ≤ p.Z :=
  add_nonneg (add_nonneg (p.top_nonneg hr _) (p.rate_nonneg _)) (p.bulk_nonneg _)

theorem bulk_add (b : ℝ) (hb : b ≤ 3 := by norm_num) :
    (p.add q).bulk b hb ≤ p.bulk b hb + q.bulk b hb := by
  refine l2_pair (p.low_cont b hb) (q.low_cont b hb) ?_
  intro t _
  simp only [Function.comp_apply,add,map_add]
  exact norm_add_le ..

theorem rate_add (b : ℝ) (hb : b ≤ 3 := by norm_num) :
    (p.add q).rate b hb ≤ p.rate b hb + q.rate b hb := by
  refine l2_pair (p.low_jet b hb) (q.low_jet b hb) ?_
  intro t _
  simp only [Function.comp_apply,add,map_add]
  exact norm_add_le ..

theorem top_add (hr : -2 ≤ r) (b : ℝ) (hb : b ≤ 3 := by norm_num) :
    (p.add q).top b hb ≤ p.top b hb + q.top b hb := by
  refine sup_le hr fun t ht => ?_
  simp only [Function.comp_apply,add,map_add]
  exact (norm_add_le ..).trans (add_le_add (p.le_top b hb ht) (q.le_top b hb ht))

theorem Z_add (hr : -2 ≤ r) : (p.add q).Z ≤ p.Z + q.Z := by
  unfold Z
  linarith only [p.top_add q hr (1/2),p.rate_add q (-1/2),p.bulk_add q 1]

theorem Z_split (hr : -2 ≤ r) : p.Z ≤ (p.sub q).Z + q.Z := by
  have he : (p.sub q).add q = p := by
    cases p; cases q; simp only [sub,add,sub_add_cancel]
  exact (congrArg Z he.symm).trans_le ((p.sub q).Z_add q hr)

end Path
end Curvature.Initial.BranchEnergy
