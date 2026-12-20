import Curvature.Weighted.WeakCalculus.Classical
import Curvature.Harmonic.Spaces
import Curvature.Harmonic.TensorNorm

/-!
# Norms for the harmonic atlas construction

Part 3, `st:harmonic-b:notation` (4) and (5). Ordered weak arrays and
their two norms are those from `Harmonic.Spaces`. In classical norms we
evaluate ordered derivatives on the open set and specify continuous
extensions separately. The tensor supremum for a Borel patch is pointwise.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic.LimitNotation
open Weighted (StringIndex directions)
open Sobolev (directional)
open Sobolev.Morrey (supSize)

section Arrays

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Weighted.Region} {m : ℕ} {f : X → E} {U : Set X}

/-- Strong convergence of the same ordered weak jets with either norm. -/
theorem strong_iff (v : ℕ → Wkp E Ω m 2) (u : Wkp E Ω m 2) :
    Tendsto (fun n => hilbertJet (v n).val) atTop (𝓝 (hilbertJet u.val)) ↔
      Tendsto (fun n => sumNorm ((v n).val - u.val)) atTop (𝓝 0) := by
  let w := fun n => (v n).val - u.val
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he (n) : hilbertJet (v n).val - hilbertJet u.val = hilbertJet (w n) :=
    (WithLp.toLp_sub _ _ _).symm
  simp_rw [he]
  constructor
  · intro h
    have ht := h.const_mul (Real.sqrt (m+1))
    rw [mul_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) fun n => (equivalent_norms (w n)).2
  · intro h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => norm_nonneg _) fun n => (equivalent_norms (w n)).1

/-- All classical partials of a fixed order, including both orders of
mixed pairs, with the pointwise Euclidean array norm. -/
def classicalArray (j : ℕ) (f : X → E) (x : X) : Array E j :=
  WithLp.toLp 2 fun σ : StringIndex j => directional (directions σ) f x

theorem classicalArray_sq (j : ℕ) (f : X → E) (x : X) :
    ‖classicalArray j f x‖ ^ 2 = ∑ σ : StringIndex j, ‖directional (directions σ) f x‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ _

theorem classicalArray_zero (f : X → E) (x : X) : ‖classicalArray 0 f x‖ = ‖f x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [classicalArray_sq, Fintype.sum_unique]
  simp [directions, directional]

theorem classicalArray_weak (hf : ContDiffOn ℝ m f Ω) {j : ℕ} (hj : j ≤ m)
    (σ : StringIndex j) :
    Sobolev.HasWeakDeriv volume Ω (directions σ) f (fun x => classicalArray j f x σ) :=
  Sobolev.directional_weak hf (vs := directions σ) (by simpa [directions] using hj)

def extendsToClosure (U : Set X) (m : ℕ) (f : X → E) : Prop :=
  ContDiffOn ℝ m f U ∧ ∀ j ≤ m, ∃ v : X → Array E j,
    ContinuousOn v (closure U) ∧ EqOn v (classicalArray j f) U

def cSize (U : Set X) (m : ℕ) (f : X → E) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (m+1), supSize U (classicalArray j f)

def holderSize (U : Set X) (m : ℕ) (α : ℝ) (f : X → E) : ℝ≥0∞ :=
  cSize U m f + holder U α (classicalArray m f)

theorem cSize_empty (m : ℕ) (f : X → E) : cSize ∅ m f = 0 := by
  simp [cSize,supSize]

theorem holderSize_empty (m : ℕ) (α : ℝ) (f : X → E) : holderSize ∅ m α f = 0 := by
  rw [holderSize, cSize_empty, holder_empty, zero_add]

theorem extendsToClosure_of_smooth {V : Set X} (hV : IsOpen V) (hs : closure U ⊆ V)
    (hf : ContDiffOn ℝ m f V) : extendsToClosure U m f := by
  refine ⟨hf.mono (subset_closure.trans hs), fun j hj => ⟨classicalArray j f, ?_, fun _ _ => rfl⟩⟩
  apply Continuous.comp_continuousOn (PiLp.continuous_toLp 2 _)
  apply continuousOn_pi.mpr
  intro σ
  exact (Sobolev.directional_contDiffOn (k := 0) (vs := directions σ) hV hf
    (by simpa [directions] using hj)).continuousOn.mono hs

theorem cSize_lt_top (hu : IsCompact (closure U)) (hf : extendsToClosure U m f) :
    cSize U m f < ⊤ := by
  apply ENNReal.sum_lt_top.mpr
  intro j hj
  obtain ⟨v,hv,he⟩ := hf.2 j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  obtain ⟨C,hC⟩ := hu.exists_bound_of_continuousOn hv
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C))
  refine iSup₂_le fun x hx => ?_
  rw [← he hx, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC x (subset_closure hx))

end Arrays

section Tensor

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {a b : ℕ}
    (T : Tensor.Field X M a b) {p : ℝ≥0∞}

/-- At infinity the supremum is taken over all points, even on a
volume-null Borel set. -/
def tensorSize (p : ℝ≥0∞) (V : Set M) : ℝ≥0∞ :=
  if p = ⊤ then ⨆ x ∈ V, ENNReal.ofReal (hg.tensorNorm (T x))
  else eLpNorm (fun x => hg.tensorNorm (T x)) p ((volumeMeasure hg).restrict V)

theorem tensorSize_top (V : Set M) : tensorSize hg T ⊤ V =
    ⨆ x ∈ V, ENNReal.ofReal (hg.tensorNorm (T x)) := by
  simp [tensorSize]

theorem tensorSize_finite_exponent (hp : 1 ≤ p) (hp' : p < ⊤) (V : Set M) :
    tensorSize hg T p V =
      (∫⁻ x in V, (ENNReal.ofReal (hg.tensorNorm (T x))) ^ p.toReal ∂volumeMeasure hg) ^
        (1 / p.toReal) := by
  rw [tensorSize, if_neg hp'.ne, eLpNorm_eq_lintegral_rpow_enorm_toReal (one_pos.trans_le hp).ne' hp'.ne]
  refine congrArg (· ^ (1 / p.toReal)) (lintegral_congr fun x => ?_)
  rw [← ofReal_norm,Real.norm_of_nonneg (show 0 ≤ hg.tensorNorm (T x) from Real.sqrt_nonneg _)]

theorem tensorSize_empty (p : ℝ≥0∞) : tensorSize hg T p ∅ = 0 := by
  simp [tensorSize]

theorem tensorSize_ricci (V : Set M) : tensorSize hg (ricci hg) 2 V = ricciSize hg V := by
  rw [tensorSize, if_neg (by norm_num)]
  rfl

end Tensor
end Curvature.Harmonic.LimitNotation
