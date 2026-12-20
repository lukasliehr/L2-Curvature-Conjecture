import Curvature.Sobolev.Ball
import Curvature.Sobolev.Morrey
import Curvature.Elliptic.Conventions

/-!
# Endpoint estimates on a smaller ball

`st:fd019-1:endpoint`. Apply the first order estimate to both the
function and its full ordered gradient. The resulting constant does
not depend on the target dimension or the ball centre.
-/

open Filter MeasureTheory Metric Set Finset TopologicalSpace
open scoped ENNReal
noncomputable section

namespace Curvature.Harmonic

open Sobolev Extension.Ball.Density
open Sobolev.Ball (region χ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : Domain 3 → E} {G : Domain 3 → Gradient 3 E}
    {T : Domain 3 → Hessian 3 E} {r R : ℝ} {c : Domain 3}

private theorem local_of_mem {Ω : Opens (Domain 3)} {V : Type*} [NormedAddCommGroup V]
    {u : Domain 3 → V} (hu : MemLp u 2 (volume.restrict (Ω : Set (Domain 3)))) :
    LocallyIntegrableOn u Ω := by
  refine (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).mpr fun K hK hc => ?_
  have hi := (hu.locallyIntegrable (by norm_num)).integrableOn_isCompact hc
  unfold IntegrableOn at hi
  rwa [Measure.restrict_restrict_of_subset hK] at hi

def endpointFactor (R : ℝ) : ℝ := S₃ * Sobolev.Ball.B R

omit [FiniteDimensional ℝ E] in
private theorem six_estimate {L : ℝ≥0∞} (hr : 0 < R)
    (hu : OrderedData (region c R) 1 2 f G T) (he : orderedSize (region c R) 1 2 f G T ≤ L) :
    ENNReal.ofReal (S₃ * Sobolev.Ball.B R * Sobolev.Ball.Q (region c R) 1 f G T) ≤
      ENNReal.ofReal (endpointFactor R) * L := by
  rw [ENNReal.ofReal_mul (mul_pos S₃_pos (Sobolev.Ball.B_pos hr)).le]
  exact mul_le_mul_right ((ENNReal.ofReal_le_ofReal (Sobolev.Ball.Q_le_sum hu)).trans
    ((ENNReal.ofReal_toReal hu.finite.ne).le.trans he)) _

set_option maxHeartbeats 600000 in
private theorem gradient_six (hr : 0 < R) (h : OrderedData (region c R) 2 2 f G T) :
    let μ := volume.restrict (ball c R)
    let L := ENNReal.ofReal (endpointFactor R) * orderedSize (region c R) 2 2 f G T
    MemLp f 6 μ ∧ MemLp G 6 μ ∧ eLpNorm f 6 μ ≤ L ∧ eLpNorm G 6 μ ≤ L := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hw : HasWeakGradient (region c R) G T :=
    (Elliptic.weak_hessian_eq (h.gradient (by decide)) (local_of_mem h.first)
      (local_of_mem h.second)).mp (h.hessian le_rfl)
  have h₁ : OrderedData (region c R) 1 2 f G T :=
    ⟨h.value,h.first,h.second,fun _ => h.gradient (by decide),fun he => by omega⟩
  have h₂ : OrderedData (region c R) 1 2 G T 0 :=
    ⟨h.first,h.second,MemLp.zero,fun _ => hw,fun he => by omega⟩
  obtain ⟨hf,hf'⟩ := Sobolev.Ball.six hr h₁
  obtain ⟨hg,hg'⟩ := Sobolev.Ball.six hr h₂
  refine ⟨hf,hg,hf'.trans (six_estimate hr h₁ ?_),hg'.trans (six_estimate hr h₂ ?_)⟩
  · simp [orderedSize]
  · simp only [orderedSize, if_pos (by decide : 1 ≤ 2), if_pos le_rfl, if_neg (by decide : ¬2 ≤ 1),
      add_zero, add_assoc]
    exact le_add_left le_rfl

def holderCost := Morrey.holderConstant 3 6
def supCost := max (Morrey.unitVolume 3 ^ (-1 / 6 : ℝ)) (Morrey.constant 3 6)

def endpointConstant (R : ℝ) :=
  1 + |supCost| * (χ.M₁ R 6 * (2 * endpointFactor R)) + endpointFactor R +
    |holderCost| * (χ.M₁ R 6 * (2 * endpointFactor R))

theorem endpointConstant_pos (hr : 0 < R) : 0 < endpointConstant R := by
  have h₀ : 0 < χ.M₁ R 6 := χ.bound_pos hr 1 6
  have h₁ : 0 < endpointFactor R := mul_pos S₃_pos (Sobolev.Ball.B_pos hr)
  unfold endpointConstant
  positivity

private theorem combine (hr : 0 < R) (a b d N : ℝ≥0∞)
    (ha : a ≤ ENNReal.ofReal supCost * (ENNReal.ofReal (χ.M₁ R 6) *
      (ENNReal.ofReal (endpointFactor R) * N + ENNReal.ofReal (endpointFactor R) * N)))
    (hb : b ≤ ENNReal.ofReal (endpointFactor R) * N)
    (hd : d ≤ ENNReal.ofReal holderCost * (ENNReal.ofReal (χ.M₁ R 6) *
      (ENNReal.ofReal (endpointFactor R) * N + ENNReal.ofReal (endpointFactor R) * N))) :
    a + b + d ≤ ENNReal.ofReal (endpointConstant R) * N := by
  let L := χ.M₁ R 6 * (2 * endpointFactor R)
  have hc : 0 < χ.M₁ R 6 := χ.bound_pos hr 1 6
  have he : 0 < endpointFactor R := mul_pos S₃_pos (Sobolev.Ball.B_pos hr)
  have hl : 0 ≤ L := by unfold L; positivity
  have hu (z : ℝ) :
      ENNReal.ofReal z * (ENNReal.ofReal (χ.M₁ R 6) *
        (ENNReal.ofReal (endpointFactor R) * N + ENNReal.ofReal (endpointFactor R) * N)) ≤
      ENNReal.ofReal (|z| * L) * N := by
    refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_abs_self z)) _).trans_eq ?_
    rw [ENNReal.ofReal_mul (abs_nonneg _), show L = _ from rfl, ENNReal.ofReal_mul hc.le,
      two_mul, ENNReal.ofReal_add he.le he.le, mul_assoc, mul_assoc, add_mul]
  refine (add_le_add (add_le_add (ha.trans (hu _)) hb) (hd.trans (hu _))).trans ?_
  rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) he.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by unfold endpointConstant L; linarith)) _

theorem endpoint (hr : 0 < r) (hrR : r < R) (h : OrderedData (region c R) 2 2 f G T) :
    ∃ v : Domain 3 → E, ContinuousOn v (ball c r) ∧ v =ᵐ[volume.restrict (ball c r)] f ∧
      (∀ w, ContinuousOn w (ball c r) → w =ᵐ[volume.restrict (ball c r)] f →
        EqOn w v (ball c r)) ∧
      MemLp G 6 (volume.restrict (ball c r)) ∧
      Morrey.supSize (ball c r) v + eLpNorm G 6 (volume.restrict (ball c r)) +
        Morrey.seminorm (ball c r) (1/2) v ≤
          ENNReal.ofReal (endpointConstant R) * orderedSize (region c R) 2 2 f G T := by
  have hR := hr.trans hrR
  obtain ⟨hf,hg,ha,hb⟩ := gradient_six hR h
  have hp : (3:ℕ) < (6:ℝ) := by norm_num
  have hmo := Morrey.on_ball hp hR (u := f) (g := G) (c := c) (by simpa using hf)
    (by simpa using hg) (h.gradient (by decide))
  simp only [ENNReal.ofReal_ofNat] at hmo
  obtain ⟨_,v,_,_,_,hc,he,hm,hl,_⟩ := hmo
  have hsub := ball_subset_ball (x := c) hrR.le
  have hμ := Measure.restrict_mono_set (volume : Measure (Domain 3)) hsub
  have hv : v =ᵐ[volume.restrict (ball c r)] f := he.filter_mono (ae_mono hμ)
  refine ⟨v,hc.mono hsub,hv,fun w hw hw' =>
    Measure.eqOn_open_of_ae_eq (hw'.trans hv.symm) isOpen_ball hw (hc.mono hsub),
    hg.mono_measure hμ, ?_⟩
  have hb' := (hm.mono hsub le_rfl le_rfl).combined hp
    (hl.trans (mul_le_mul_right (add_le_add ha hb) _))
  rw [show (1/2:ℝ) = Morrey.exponent 3 6 by norm_num [Morrey.exponent]]
  exact combine hR _ _ _ _ hb'.2 ((eLpNorm_mono_measure _ hμ).trans hb) hb'.1

end Curvature.Harmonic
