import Curvature.Weighted.Spaces
import Curvature.Measure.Holder

/-!
# The test actions and the graph of weighted derivatives

The actual maps in Lemma 5.12, `st:weighted:complete`. Scalar tests
are real valued even in the complex case. Both sides of the weak
identity are continuous linear in the weighted tuple.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions

noncomputable section

namespace Curvature.Weighted

abbrev Slot (Ω : Region) (E : Type*) [NormedAddCommGroup E] := Lp E 2 (vol Ω)
abbrev Tuple (Ω : Region) (s : ℕ) (E : Type*) [NormedAddCommGroup E] :=
  PiLp 2 (fun _ : JetIndex s => Slot Ω E)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Region} {s : ℕ} {δ : ℝ} {α : Index}

/-- Recover an unweighted representative of one component. -/
def unweight (δ : ℝ) (α : Index) (u : Slot Ω E) (x : X) : E :=
  (factor δ α x)⁻¹ • u x

theorem unweight_measurable (δ : ℝ) (α : Index) (u : Slot Ω E) :
    AEStronglyMeasurable (unweight δ α u) (vol Ω) :=
  (invFactor_continuous δ α).aestronglyMeasurable.smul (Lp.memLp u).1

theorem unweight_local (δ : ℝ) (α : Index) (u : Slot Ω E) :
    LocalL2 Ω (unweight δ α u) := by
  intro K hK hc
  obtain ⟨C, hC⟩ := hc.bddAbove_image (invFactor_continuous δ α).continuousOn
  have hm := Measure.restrict_mono_set (volume : Measure X) hK
  refine ((Lp.memLp u).mono_measure hm).of_le_mul (c := C)
    ((unweight_measurable δ α u).mono_measure hm) ?_
  filter_upwards [self_mem_ae_restrict hc.measurableSet] with x hx
  rw [unweight, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (factor_pos _ _ _).le)]
  exact mul_le_mul_of_nonneg_right (hC ⟨x, hx, rfl⟩) (norm_nonneg _)

/-- Test factor for pairing against a weighted entry. -/
def multiplier (δ : ℝ) (α : Index) (φ : 𝓓(Ω, ℝ)) (x : X) : ℝ :=
  φ x * (factor δ α x)⁻¹

theorem multiplier_mem (δ : ℝ) (α : Index) (φ : 𝓓(Ω, ℝ)) :
    MemLp (multiplier δ α φ) 2 (vol Ω) :=
  (φ.continuous.mul (invFactor_continuous δ α)).memLp_of_hasCompactSupport
    (φ.hasCompactSupport.mul_right (f' := fun x => (factor δ α x)⁻¹))

private theorem product_bound {m : X → ℝ} (hm : MemLp m 2 (vol Ω)) (u : Slot Ω E) :
    Integrable (fun x => m x • u x) (vol Ω) ∧
    ‖∫ x, m x • u x ∂vol Ω‖ ≤ ‖hm.toLp m‖ * ‖u‖ := by
  obtain ⟨hi, _, _, h⟩ := holder_of_ae_le_mul (r := 1) (by rw [inv_one]; exact ENNReal.inv_two_add_inv_two) hm (Lp.memLp u)
    (h := fun x => m x • u x) (hm.1.smul (Lp.memLp u).1) zero_le_one
    (.of_forall fun x => by simp [norm_smul])
  refine ⟨memLp_one_iff_integrable.mp hi, (norm_integral_le_lintegral_norm _).trans ?_⟩
  rw [Lp.norm_toLp, eLpNorm_one_eq_lintegral_enorm, Lp.norm_toLp _ (Lp.memLp u), one_mul] at h
  rw [Lp.norm_def u]
  simpa only [ofReal_norm] using h

variable (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]

/-- Pair a weighted entry with a real test, including the inverse weight. -/
def testMap (δ : ℝ) (α : Index) (φ : 𝓓(Ω, ℝ)) : Slot Ω E →L[𝕜] E := by
  let m := multiplier δ α φ
  have hm := multiplier_mem δ α φ
  let L : Slot Ω E →ₗ[𝕜] E :=
    { toFun := fun u => ∫ x, m x • u x ∂vol Ω
      map_add' := by
        intro u v
        rw [← integral_add (product_bound hm u).1 (product_bound hm v).1]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add u v] with x hx
        rw [hx, Pi.add_apply, smul_add]
      map_smul' := by
        intro c u
        rw [RingHom.id_apply, ← integral_smul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c u] with x hx
        rw [hx, Pi.smul_apply, smul_comm] }
  exact L.mkContinuous ‖hm.toLp m‖ fun u => (product_bound hm u).2

theorem testMap_apply (δ : ℝ) (α : Index) (φ : 𝓓(Ω, ℝ)) (u : Slot Ω E) :
    testMap 𝕜 δ α φ u = ∫ x in (Ω : Set X), φ x • unweight δ α u x := by
  change (∫ x, multiplier δ α φ x • u x ∂vol Ω) = _
  simp only [multiplier, unweight, mul_smul, vol]

/-- One oriented weak equation in the finite Hilbert sum of L² spaces. -/
def weakTest (δ : ℝ) (α : JetIndex s) (φ : 𝓓(Ω, ℝ)) : Tuple Ω s E →L[𝕜] E :=
  let π := PiLp.proj 2 (𝕜 := 𝕜) (fun _ : JetIndex s => Slot Ω E)
  (testMap 𝕜 δ α.val φ).comp (π α) -
    ((-1 : ℝ) ^ degree α.val) •
      (testMap 𝕜 δ 0 (Sobolev.testD (Sobolev.coordinateDirections α.val) φ)).comp (π (zeroIndex s))

theorem weakTest_eq_zero (δ : ℝ) (α : JetIndex s) (φ : 𝓓(Ω, ℝ)) (u : Tuple Ω s E) :
    weakTest 𝕜 δ α φ u = 0 ↔
      (∫ x in (Ω : Set X), φ x • unweight δ α.val (u α) x) =
        ((-1 : ℝ) ^ degree α.val) • ∫ x in (Ω : Set X),
          Sobolev.testD (Sobolev.coordinateDirections α.val) φ x •
            unweight δ 0 (u (zeroIndex s)) x := by
  simp only [weakTest, sub_apply, ContinuousLinearMap.comp_apply,
    smul_apply, testMap_apply, sub_eq_zero]
  rfl

/-- The subspace of tuples satisfying every weak equation. -/
def graph (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] (Ω : Region) (s : ℕ) (δ : ℝ) :
    Submodule 𝕜 (Tuple Ω s E) :=
  ⨅ α : JetIndex s, ⨅ φ : 𝓓(Ω, ℝ), (weakTest 𝕜 δ α φ).ker

theorem mem_graph {u : Tuple Ω s E} :
    u ∈ graph 𝕜 E Ω s δ ↔ ∀ α : JetIndex s, ∀ φ : 𝓓(Ω, ℝ), weakTest 𝕜 δ α φ u = 0 := by
  simp [graph, Submodule.mem_iInf]

theorem graph_closed (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] (Ω : Region) (s : ℕ) (δ : ℝ) :
    IsClosed (graph 𝕜 E Ω s δ : Set (Tuple Ω s E)) := by
  have he : (graph 𝕜 E Ω s δ : Set (Tuple Ω s E)) =
      ⋂ α : JetIndex s, ⋂ φ : 𝓓(Ω, ℝ), ((weakTest 𝕜 (E := E) δ α φ).ker : Set (Tuple Ω s E)) := by
    ext u
    simp only [SetLike.mem_coe, mem_graph, mem_iInter, LinearMap.mem_ker]
    rfl
  rw [he]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => ContinuousLinearMap.isClosed_ker _

end Curvature.Weighted
