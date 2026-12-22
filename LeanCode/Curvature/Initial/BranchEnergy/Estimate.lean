import Curvature.Initial.BranchEnergy.Norms
import Curvature.Initial.BranchEnergy.RealCoefficient

/-!
# One resolvent for a divergence source

Lemma `st:fd069-2:branch-energy`. The hypotheses on the scalar
paths use only one integer order from the specified family. The
trace is taken over every point of the closed prefix.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.BranchEnergy
open PlanarHeat (I measure)
open Parabolic.Graph (Plane)
open ForcedStrip.Norms (size)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 480000

variable {r σ : ℝ} {K dK : Matrix} {p q g : Scalar} {F dF : Vector}
    {P G : Path r} {V W : Fin 2 → Path r}

theorem mixed_zero (hp : Smooth r p) :
    mixed r 0 p = eLpNorm (fun t => eLpNorm (p t) 2 volume) 2 (measure r) := by
  refine eLpNorm_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_)
  exact (ForcedStrip.Norms.size_zero (hp.lifted t ht).continuous.aestronglyMeasurable).trans
    (embed_norm (p t) 2)

theorem Lift.measurable (hp : Lift P p) {b : ℝ} (hb : b ≤ 3) :
    AEMeasurable (level b p) (measure r) :=
  ((P.low_cont b hb).enorm.congr (fun _ ht => hp.level_eq hb ht)).aemeasurable measurableSet_Icc

theorem Lift.rate_measurable (hp : Lift P p) (hr : -2 < r) (hd : TimeJet r p q)
    {b : ℝ} (hb : b ≤ 3) : AEMeasurable (level b q) (measure r) :=
  ((P.low_jet b hb).enorm.congr
    (fun _ ht => ((hp.jet.rate hr hd.lifted ht).lower hb).size_eq)).aemeasurable measurableSet_Icc

theorem source_formula (hr : -2 < r) (hf : ∀ i, Lift (V i) (F i))
    (hd : ∀ i, TimeJet r (F i) (dF i)) (g : Scalar) :
    source r F dF g =
      eLpNorm (fun t => length (fun i => eLpNorm (F i t) 2 volume)) 2 (measure r) +
      eLpNorm (fun t => length (fun i => level (-1) (dF i) t)) 2 (measure r) +
      mixed r (-1/2) g := by
  rw [source,mixedVector_eq _ (fun i => (hf i).measurable (by norm_num : (0:ℝ) ≤ 3)),
    mixedVector_eq _ (fun i => (hf i).rate_measurable hr (hd i) (by norm_num : (-1:ℝ) ≤ 3))]
  refine congrArg (fun x => x + _ + _) (eLpNorm_congr_ae ?_)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
  apply congrArg length
  funext i
  exact (ForcedStrip.Norms.size_zero
    ((hf i).smooth.lifted t ht).continuous.aestronglyMeasurable).trans (embed_norm _ _)

theorem estimate_paths (hr : -1 ≤ r) (ht : r ≤ 2)
    (hp : Lift P p) (hq : TimeJet r p q) (sq : Smooth r q) (hg : Lift G g)
    (hf : ∀ i, Lift (V i) (F i)) (hd : ∀ i, TimeJet r (F i) (dF i))
    (hw : ∀ i, Lift (W i) (flux K p i))
    (sk : ∀ i j, Smooth r (K i j)) (hk : Coefficients r (matrix K) (matrix dK) σ)
    (hs : σ ≤ threshold) (hp₀ : ∀ y, p (-2) y = 0) (hf₀ : ∀ i y, F i (-2) y = 0)
    (he : Classical r p q g F K) :
    energy r p q ≤ ENNReal.ofReal constant * source r F dF g := by
  have hr' : -2 < r := by linarith
  have hh := complex hr ht hp.jet hq.lifted sq.lifted hg.jet (fun i => (hf i).jet)
    (fun i => flux_jet hp.smooth (hw i)) hk hs
    (fun y => by simp [lift,embed,hp₀]) (fun i y => by simp [lift,embed,hf₀])
    (he.lifted hp.smooth (fun i => (hf i).smooth) sk)
  rw [source_eq hr' hf hd hg,← ENNReal.ofReal_mul (zero_le_one.trans constant_one)]
  exact (hp.energy_le hr' hq).trans (ENNReal.ofReal_le_ofReal hh)

def Regular (r : ℝ) (f : Scalar) : Prop := ∃ u : Path r, Lift u f

theorem estimate (hr : -1 ≤ r) (ht : r ≤ 2)
    (hp : Regular r p) (hq : TimeJet r p q) (sq : Smooth r q) (hg : Regular r g)
    (hf : ∀ i, Regular r (F i)) (hd : ∀ i, TimeJet r (F i) (dF i))
    (hw : ∀ i, Regular r (flux K p i))
    (sk : ∀ i j, Smooth r (K i j)) (sdk : ∀ i j, Smooth r (dK i j))
    (dt : ∀ i j, TimeJet r (K i j) (dK i j))
    (hp₀ : ∀ y, p (-2) y = 0) (hf₀ : ∀ i y, F i (-2) y = 0)
    (he : Classical r p q g F K) (hs : coefficientSize r K dK ≤ ENNReal.ofReal threshold) :
    energy r p q ≤ ENNReal.ofReal constant * source r F dF g ∧ source r F dF g < ⊤ := by
  obtain ⟨P,hP⟩ := hp
  obtain ⟨G,hG⟩ := hg
  choose V hV using hf
  choose W hW using hw
  refine ⟨estimate_paths hr ht hP hq sq hG hV hd hW sk
    (of_coefficientSize threshold_pos.le sk sdk dt hs) le_rfl hp₀ hf₀ he,?_⟩
  rw [source_eq (by linarith) hV hd hG]
  exact ENNReal.ofReal_lt_top

end Curvature.Initial.BranchEnergy
