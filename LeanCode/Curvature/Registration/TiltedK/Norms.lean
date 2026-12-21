import Curvature.Registration.TiltedK.Coordinates
import Curvature.Registration.TiltedK.Scalar
import Curvature.Registration.TiltedK.Transfer

/-!
# Full reference norms and arbitrary chart heights

For `st:fd034-2:tilted-k` restrict each of the three separate
suprema to the actual reference fibre. The fourth term, the
acceleration, can be discarded for this particular estimate.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold

noncomputable section

namespace Curvature.Registration.CapReference

open Harmonic (X volumeMeasure)
open Temporal (Leaf)
open Scalar (Target)
open Sobolev (axis)
open TiltedK (times)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [T2Space M] [SecondCountableTopology M]
    {p : CapParameters} {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {τ : M → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J τ s)] [∀ s : J, IsManifold S ∞ (Leaf J τ s)]
    (R : CapReference p I g J τ)

variable [MeasurableSpace M] [BorelSpace M]

local instance countableLeaf (L : M → Prop) : SecondCountableTopology (Subtype L) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

theorem finite_bounds (hb : R.Bounded) :
    R.qLp 2 ≠ ⊤ ∧ R.qLp 6 ≠ ⊤ ∧ R.wLp ≠ ⊤ ∧
      (R.qLp 2).toReal + (R.qLp 6).toReal + R.wLp.toReal ≤ p.M * p.η := by
  have hh : R.qLp 2 + R.qLp 6 + R.wLp ≤ ENNReal.ofReal (p.M * p.η) :=
    (le_self_add).trans hb
  have hf := (hh.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨h₀,h₃⟩ := ENNReal.add_ne_top.mp hf
  obtain ⟨h₁,h₂⟩ := ENNReal.add_ne_top.mp h₀
  refine ⟨h₁,h₂,h₃,?_⟩
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rwa [ENNReal.toReal_add h₀ h₃,ENNReal.toReal_add h₁ h₂,
    ENNReal.toReal_ofReal (mul_nonneg (zero_le_one.trans p.one_le) p.eta_nonneg)] at he

/-- Slice charts are needed only on the indicated ball and only at
times in the fixed comparison box. -/
theorem estimate_of_charts (hs : p.σ = -1) (hb : R.Bounded) {r : ℝ} (hr : r ≤ p.R)
    (hC : ∀ t ∈ times, ∃ a : J, ∃ C : MetricCoordinates S (Leaf J τ a),
      ball (0:X) r ⊆ C.source ∧
      (∀ x ∈ ball (0:X) r, (C.toFun x).val = R.y.invFun (Einstein.point t x)) ∧
      ∀ x ∈ ball (0:X) r, ∀ v, p.M⁻¹ * ‖v‖ ^ 2 ≤
        C.form (inducedField S I (Temporal.inclusion J τ a) g) x v v ∧
        C.form (inducedField S I (Temporal.inclusion J τ a) g) x v v ≤ p.M * ‖v‖ ^ 2)
    {f : X → ℝ} (hm : Measurable ((ball (0:X) r).restrict f))
    (hf : ∀ x ∈ ball (0:X) r, f x ∈ times) :
    MemLp (fun x => R.chartQ (f x,x)) 4 (volume.restrict (ball (0:X) r)) ∧
      lpNorm (fun x => R.chartQ (f x,x)) 4 (volume.restrict (ball (0:X) r)) ≤ p.K₄ * p.η := by
  obtain ⟨h₂,h₆,hD,hbound⟩ := R.finite_bounds hb
  obtain ⟨hq,hw⟩ := R.chart_continuous hs
  have hmom (u : M → ℝ) (hu : Continuous u) (k : ℕ) (hk : k ≠ 0)
      (A : ℝ≥0∞) (hA : A ≠ ⊤)
      (hu' : ∀ a : J, eLpNorm (fun x : Leaf J τ a => u x.val) k
        (volumeMeasure (R.spatial a)) ≤ A)
      (t : ℝ) (ht : t ∈ times) :
      (∫ x in ball (0:X) r, u (R.y.invFun (Einstein.point t x)) ^ k) ≤
        p.M ^ (3/2:ℝ) * A.toReal ^ k := by
    obtain ⟨a,C,hh,hx,hg⟩ := hC t ht
    have hu'' : eLpNorm (fun x : Leaf J τ a => u x.val) k (volumeMeasure (R.spatial a)) ≤
        ENNReal.ofReal A.toReal := by rw [ENNReal.ofReal_toReal hA]; exact hu' a
    refine le_trans (le_of_eq ?_) (TiltedK.chart_integral (R.spatial a) C p.one_le hh hg
      (hu.measurable.comp measurable_subtype_coe) hk ENNReal.toReal_nonneg hu'')
    refine setIntegral_congr_fun measurableSet_ball fun x h => ?_
    dsimp only [Function.comp_apply]
    rw [hx x h]
  refine TiltedK.scalar hr p.one_le p.eta_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg hbound hq hw (fun _ _ => ⟨R.q_nonneg _,R.w_nonneg _⟩)
    (R.chart_derivative hs) ?_ ?_ ?_ hm hf
  · exact hmom R.q R.q_continuous 2 (by decide) _ h₂ fun a => by
      norm_num
      exact le_iSup_of_le a le_rfl
  · exact hmom R.q R.q_continuous 6 (by decide) _ h₆ fun a => by
      norm_num
      exact le_iSup_of_le a le_rfl
  · exact hmom R.w R.w_continuous 2 (by decide) _ hD fun a => by
      norm_num
      exact le_iSup_of_le a le_rfl

end Curvature.Registration.CapReference
