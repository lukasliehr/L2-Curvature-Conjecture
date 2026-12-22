import Curvature.Initial.BranchEnergy.Real

/-!
# Norms of the real fields on the closed interval

The trace is the supremum over all times. The divergence source
uses the square sum in its two indices, equivalently the time L²
norm of the slice square sum.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.BranchEnergy
open PlanarHeat (I measure l2 mem)
open Parabolic.Graph (Plane)
open ForcedStrip.Norms (Horizontal Represents size)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 480000

def level (b : ℝ) (p : Scalar) (s : ℝ) := size b (lift p s)
def mixed (r b : ℝ) (p : Scalar) := eLpNorm (level b p) 2 (measure r)
def top (r b : ℝ) (p : Scalar) := ⨆ t ∈ I r, level b p t

def length (v : Fin 2 → ℝ≥0∞) := (∑ i, v i ^ 2) ^ (1/2:ℝ)
def mixedVector (r b : ℝ) (F : Vector) := length fun i => mixed r b (F i)

def energy (r : ℝ) (p q : Scalar) := top r (1/2) p + mixed r (-1/2) q + mixed r 1 p
def source (r : ℝ) (F dF : Vector) (g : Scalar) :=
  mixedVector r 0 F + mixedVector r (-1) dF + mixed r (-1/2) g

variable {r b : ℝ} {p q g : Scalar} {F dF : Vector}
    {P G : Path r} {V : Fin 2 → Path r}

theorem length_eq (f : Fin 2 → ℝ) (hf : ∀ i, 0 ≤ f i) :
    length (fun i => ENNReal.ofReal (f i)) = ENNReal.ofReal (squareSum f) := by
  unfold length squareSum
  rw [Real.sqrt_eq_rpow,← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [fun i => ENNReal.ofReal_pow (hf i)]

theorem length_sq (v : Fin 2 → ℝ≥0∞) : length v ^ 2 = ∑ i, v i ^ 2 := by
  rw [length,show (1 / 2 : ℝ) = (↑(2 : ℕ))⁻¹ by norm_num,
    ENNReal.rpow_inv_natCast_pow (by decide : (2:ℕ) ≠ 0)]

theorem mixedVector_eq (F : Vector) (hm : ∀ i, AEMeasurable (level b (F i)) (measure r)) :
    mixedVector r b F = eLpNorm (fun t => length fun i => level b (F i) t) 2 (measure r) := by
  have he (f : ℝ → ℝ≥0∞) : eLpNorm f 2 (measure r) ^ 2 = ∫⁻ s, f s ^ 2 ∂measure r := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := measure r) (p := 2) two_ne_zero
  have ha (u : ℝ≥0∞) : (u^2)^(1/2:ℝ) = u := by
    rw [show (1 / 2 : ℝ) = (↑(2 : ℕ))⁻¹ by norm_num,
      ENNReal.pow_rpow_inv_natCast (by decide : (2:ℕ) ≠ 0)]
  have hs : mixedVector r b F ^ 2 =
      eLpNorm (fun t => length fun i => level b (F i) t) 2 (measure r) ^ 2 := by
    rw [mixedVector,length_sq,he]
    simp only [mixed,he,length_sq]
    exact (lintegral_finsetSum' (f := fun i s => level b (F i) s ^ 2)
      Finset.univ (fun i _ => (hm i).pow_const (2:ℕ))).symm
  exact (ha _).symm.trans ((congrArg (fun z : ℝ≥0∞ => z^(1/2:ℝ)) hs).trans (ha _))

theorem Lift.level_eq (h : Lift P p) (hb : b ≤ 3) {s : ℝ} (hs : s ∈ I r) :
    level b p s = ‖down b hb (P.val s)‖ₑ :=
  ((h.represents s hs).lower hb).size_eq

theorem Lift.mixed_eq (h : Lift P p) (hb : b ≤ 3) :
    mixed r b p = ENNReal.ofReal (P.bulk b hb) := by
  have he : level b p =ᵐ[measure r] fun s => ‖(down b hb ∘ P.val) s‖ₑ :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ hs => h.level_eq hb hs
  rw [mixed,eLpNorm_congr_ae he,eLpNorm_enorm,Path.bulk,l2,
    ENNReal.ofReal_toReal (mem (P.low_cont b hb)).2.ne]

theorem Lift.top_le (h : Lift P p) (hb : b ≤ 3) :
    top r b p ≤ ENNReal.ofReal (P.top b hb) := by
  refine iSup_le fun t => iSup_le fun ht => ?_
  rw [h.level_eq hb ht,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (P.le_top b hb ht)

theorem Lift.rate_eq (h : Lift P p) (hr : -2 < r) (hd : TimeJet r p q) (hb : b ≤ 3) :
    mixed r b q = ENNReal.ofReal (P.rate b hb) := by
  have he : level b q =ᵐ[measure r] fun s => ‖(down b hb ∘ P.dt) s‖ₑ :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ hs =>
      ((h.jet.rate hr hd.lifted hs).lower hb).size_eq
  rw [mixed,eLpNorm_congr_ae he,eLpNorm_enorm,Path.rate,l2,
    ENNReal.ofReal_toReal (mem (P.low_jet b hb)).2.ne]

theorem Lift.energy_le (h : Lift P p) (hr : -2 < r) (hd : TimeJet r p q) :
    energy r p q ≤ ENNReal.ofReal P.Z := by
  rw [energy,h.mixed_eq (by norm_num : (1:ℝ) ≤ 3),
    h.rate_eq hr hd (by norm_num : (-1/2:ℝ) ≤ 3),Path.Z,
    ENNReal.ofReal_add (add_nonneg (P.top_nonneg hr.le _) (P.rate_nonneg _))
      (P.bulk_nonneg _),
    ENNReal.ofReal_add (P.top_nonneg hr.le _) (P.rate_nonneg _)]
  exact add_le_add (add_le_add (h.top_le _) le_rfl) le_rfl

theorem source_eq (hr : -2 < r) (hf : ∀ i, Lift (V i) (F i))
    (hd : ∀ i, TimeJet r (F i) (dF i)) (hg : Lift G g) :
    source r F dF g = ENNReal.ofReal (Path.flux V + G.bulk (-1/2)) := by
  rw [source,mixedVector,mixedVector,hg.mixed_eq (by norm_num : (-1/2:ℝ) ≤ 3),
    ENNReal.ofReal_add (Path.flux_nonneg _) (G.bulk_nonneg _),Path.flux,
    ENNReal.ofReal_add (show 0 ≤ squareSum (fun i => (V i).bulk 0) from Real.sqrt_nonneg _) (show 0 ≤ squareSum (fun i => (V i).rate (-1)) from Real.sqrt_nonneg _)]
  simp only [fun i => (hf i).mixed_eq (by norm_num : (0:ℝ) ≤ 3),
    fun i => (hf i).rate_eq hr (hd i) (by norm_num : (-1:ℝ) ≤ 3)]
  rw [length_eq _ (fun i => (V i).bulk_nonneg 0),length_eq _ (fun i => (V i).rate_nonneg (-1))]

end Curvature.Initial.BranchEnergy
