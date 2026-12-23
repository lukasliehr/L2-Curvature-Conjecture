import Curvature.Atoms.Sheet.SameRange
import Curvature.Optical.Lapse.Labels.Basic
import Curvature.Optical.Section.Critical.Length
import Curvature.ProductSlab.SliceNorms
import Curvature.Recovery.Setting.Norms

/-!
# Frames and time suprema on a normal product

For `st:fd178-1:trace`. An orthonormal frame of the leaves computes the entrywise derivative of an
array along each leaf. On a normal product over `ℝ³` the slice norms of a continuous array are lower
semicontinuous in time, so their essential supremum over a closed interval is attained as a supremum
over all times, including the two ends.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery
open Coarea (TemporalSlab)
open Connection (Setting)
open CoordinateDensity (differentialLength differentialLength_frame)
open DivCurl (arrayNorm)
open Harmonic (X volumeMeasure)
open NormalLapse.Product (G)
open Observer (OrthoFrame)
open Optical.Section.Critical (arrayRate arrayRate_frame)
open ProductSlab (metricNorm)
open SliceMeasurable (timeMeasure)

local notation "S₃" => 𝓘(ℝ,X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} {κ : Type*}

/-- A smooth orthonormal frame `(e₁,e₂,e₃)` of the leaves of the clock `t`. -/
structure LeafTriad (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (g : BilinearField I M)
    (t : M → ℝ) (e : Fin 3 → ∀ p : M, TangentSpace I p) : Prop where
  smooth : ∀ i, SmoothField I (e i)
  tangent : ∀ i p, mvfderiv I t p (e i p) = 0
  ortho : ∀ i k p, g p (e i p) (e k p) = if i = k then 1 else 0

/-- The array `dU = (e_i U_b)` of the derivatives of the entries along the frame. -/
def frameGrad (e : Fin 3 → ∀ p : M, TangentSpace I p) (U : M → κ → ℝ) (p : M)
    (a : Fin 3 × κ) : ℝ := mvfderiv I (fun q => U q a.2) p (e a.1 p)

omit [FiniteDimensional ℝ E] in
theorem frameGrad_smooth {e : Fin 3 → ∀ p : M, TangentSpace I p} (he : LeafTriad I g t e)
    {U : M → κ → ℝ} (hU : SmoothArray I U) : SmoothArray I (frameGrad e U) :=
  fun a => (hU a.2).directional (he.smooth a.1)

/-- The spatial vectors of the frame of a connection setting. -/
theorem triad_setting (C : Setting I g t) : LeafTriad I g t fun i => C.e i.succ where
  smooth i := C.smooth i.succ
  tangent i p := C.e_clock i p
  ortho i k p := by
    rw [C.gram]
    simp [Connection.sign,Fin.succ_inj]

theorem frameGrad_setting (C : Setting I g t) (U : M → κ → ℝ) :
    frameGrad (fun i => C.e i.succ) U = grad C U := rfl

variable {J : Time.Domain} {P : J → Type*} [∀ r, TopologicalSpace (P r)]
  [∀ r, ChartedSpace X (P r)] [∀ r, IsManifold 𝓘(ℝ,X) ∞ (P r)] {j : ∀ r, P r → M}
  (h : TemporalSlab (V := X) I g J t P j)
include h

/-- The frame of the leaves lifts to an orthonormal basis of each tangent space of a leaf. -/
theorem LeafTriad.lift {e : Fin 3 → ∀ p : M, TangentSpace I p} (he : LeafTriad I g t e) (r : J)
    (x : P r) : ∃ B : Basis (Fin 3) ℝ (TangentSpace S₃ x),
      OrthoFrame (inducedField S₃ I (j r) g x).toBilinForm B ∧
        ∀ i, mfderiv S₃ I (j r) x (B i) = e i (j r x) := by
  have hk (i : Fin 3) : ∃ v : TangentSpace S₃ x, mfderiv S₃ I (j r) x v = e i (j r x) := by
    have hi : e i (j r x) ∈ LinearMap.ker (mvfderiv I t (j r x)).toLinearMap := he.tangent i _
    rwa [← h.tangent_eq_ker r x] at hi
  choose v hv using hk
  have ho (i k : Fin 3) : inducedField S₃ I (j r) g x (v i) (v k) = if i = k then 1 else 0 := by
    rw [inducedField_apply,hv,hv]
    exact he.ortho i k _
  have hl : LinearIndependent ℝ v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc k => ?_
    have h₀ : inducedField S₃ I (j r) g x (v k) (∑ i, c i • v i) = 0 := by rw [hc,map_zero]
    simpa only [map_sum,map_smul,ho,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
      Finset.mem_univ,if_true] using h₀
  have hd : Fintype.card (Fin 3) = finrank ℝ (TangentSpace S₃ x) :=
    (Fintype.card_fin 3).trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm
  letI : FiniteDimensional ℝ (TangentSpace S₃ x) := tangent_finite S₃ x
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hl hd,fun i k => ?_,fun i => ?_⟩
  · rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact ho i k
  · rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact hv i

/-- The entrywise derivative along a leaf has the length of the array `dU`. -/
theorem LeafTriad.rate {e : Fin 3 → ∀ p : M, TangentSpace I p} (he : LeafTriad I g t e) [Fintype κ]
    {U : M → κ → ℝ} (hU : SmoothArray I U) (r : J) (x : P r) :
    arrayRate (h.slice_metric r) (fun z => (WithLp.toLp 2 (U (j r z)) : EuclideanSpace ℝ κ)) x =
      arrayNorm (frameGrad e U (j r x)) := by
  obtain ⟨B,hB,hj⟩ := he.lift h r x
  have hs (b : κ) : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ fun z => U (j r z) b :=
    (Coarea.scalar_contMDiff (hU b)).comp (h.smooth r)
  let V : P r → EuclideanSpace ℝ κ := fun z => WithLp.toLp 2 (U (j r z))
  have hV : MDifferentiableAt S₃ 𝓘(ℝ,EuclideanSpace ℝ κ) V x :=
    ((EuclideanSpace.equiv κ ℝ).symm.contDiff.contMDiff.comp
      (contMDiff_pi_space.mpr hs)).mdifferentiable (by simp) x
  have hd (b : κ) (i : Fin 3) : mvfderiv S₃ V x (B i) b = frameGrad e U (j r x) (i,b) := by
    let Q : EuclideanSpace ℝ κ →L[ℝ] ℝ := EuclideanSpace.proj b
    have h₁ := mfderiv_comp_apply x (g := Q) (f := V) Q.mdifferentiableAt hV (B i)
    rw [Q.mfderiv_eq] at h₁
    have h₂ := mfderiv_comp_apply x ((Coarea.scalar_contMDiff (hU b)).mdifferentiable
      (by simp) (j r x)) ((h.smooth r).mdifferentiable (by simp) x) (B i)
    rw [hj] at h₂
    exact h₁.symm.trans h₂
  refine (arrayRate_frame (h.slice_metric r) hB).trans (congrArg Real.sqrt ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖mvfderiv S₃ V x (B i)‖ ^ 2 = _
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun b _ => by rw [hd,Real.norm_eq_abs,sq_abs]

/-- The differential of a scalar along a leaf has the length of the array `(e_i f)`. -/
theorem LeafTriad.differential {e : Fin 3 → ∀ p : M, TangentSpace I p} (he : LeafTriad I g t e)
    {f : M → ℝ} (hf : SmoothScalar I f) (r : J) (x : P r) :
    differentialLength (inducedField S₃ I (j r) g) (f ∘ j r) x =
      arrayNorm (frameGrad e (single f) (j r x)) := by
  obtain ⟨B,hB,hj⟩ := he.lift h r x
  refine (differentialLength_frame (h.slice_metric r) hB _).trans (congrArg Real.sqrt ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₂ := mfderiv_comp_apply x ((Coarea.scalar_contMDiff hf).mdifferentiable
    (by simp) (j r x)) ((h.smooth r).mdifferentiable (by simp) x) (B i)
  rw [hj] at h₂
  rw [Fintype.sum_unique,Real.norm_eq_abs,sq_abs]
  exact congrArg (· ^ 2) h₂

section Time

variable [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)] [∀ r, SecondCountableTopology (P r)]

/-- The leaves of a temporal slab with the volumes `dμ_t` of the induced metrics. -/
def slabLeaves : Leaves J.toInterval P M where
  map := j
  measure s := volumeMeasure (h.slice_metric s)
  lapse := lapse I g t

variable {F : ℝ × X → M} (Q : NormalLapse.Product (V := X) I g J t F) {r s : ℝ}
  (hs : Icc r s ⊆ J.carrier)

omit [∀ r, ChartedSpace X (P r)] [∀ r, TopologicalSpace (P r)] h in
include Q hs in
/-- The coefficients of the slice metrics in a normal product are continuous up to the caps. -/
theorem product_form : Continuous fun z : Icc r s × X =>
    CoordinateDensity.form (d := 3) (G I g F z.1.val) z.2 := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  obtain ⟨C,hC⟩ := Q.patch Optical.Lapse.Labels.ident_mem (hs z.1.property) (mem_univ z.2)
  have ho := C.block.ambient.isOpen.mem_nhds hC
  have hι : Continuous fun z : Icc r s × X => ((z.1.val,z.2) : ℝ × X) := by fun_prop
  refine ((C.block.spatial.continuousOn.continuousAt ho).comp
    (f := fun z : Icc r s × X => ((z.1.val,z.2) : ℝ × X)) hι.continuousAt).congr ?_
  filter_upwards [hι.continuousAt.preimage_mem_nhds ho] with y hy
  exact (C.spatial y.1.val (hs y.1.property) y.2 (mem_univ _) hy).trans
    (congrFun (Optical.Lapse.Labels.coefficients_ident _) y.2)

variable [Fintype κ]

/-- The slice norms in the coordinates of the normal product. -/
theorem slab_slice (U : M → κ → ℝ) (p : ℝ≥0∞) (τ : Icc r s) :
    (slabLeaves h).slice p U ⟨τ.val,hs τ.property⟩ =
      metricNorm (fun τ : Icc r s => Q.slice_metric (hs τ.property)) p
        (fun z => arrayNorm (U (F (z.1.val,z.2)))) τ := by
  let ρ : J := ⟨τ.val,hs τ.property⟩
  obtain ⟨e,he,hm⟩ := Atoms.exists_isometry (EuclideanSpace.basisFun (Fin 3) ℝ) (h.smooth ρ)
    (Q.leaf_smooth ρ.property) (h.embedding ρ) (Q.leaf_embedding ρ.property) (h.immersion ρ)
    (Q.leaf_injective ρ.property) ((h.levels ρ).trans (Q.levels ρ).symm) (h.slice_metric ρ)
    (Q.slice_metric ρ.property)
  have hn := (e.toHomeomorph.measurableEmbedding).eLpNorm_map_measure
    (g := fun x => arrayNorm (U (F (τ.val,x)))) (p := p) (μ := volumeMeasure (h.slice_metric ρ))
  refine Eq.trans ?_ (hn.symm.trans
    (congrArg (fun μ : Measure X => eLpNorm (fun x => arrayNorm (U (F (τ.val,x)))) p μ) hm.map_eq))
  exact congrArg (fun u => eLpNorm u p (volumeMeasure (h.slice_metric ρ)))
    (funext fun x => congrArg (fun q => arrayNorm (U q)) (congrFun he x).symm)

include Q in
/-- Over an interval of positive length the essential supremum in time of the slice norms of a
continuous array is their supremum over all times, including both ends. -/
theorem slab_mixed_top (hrs : r < s) {U : M → κ → ℝ} (hU : Continuous U) {p : ℝ≥0∞}
    (hp : 1 ≤ p) : let ℓ := (slabLeaves h).cut (K := ⟨Icc r s,ordConnected_Icc⟩) hs
    ℓ.mixed ⊤ p U = ℓ.sup p U := by
  intro ℓ
  have hF : Continuous fun z : Icc r s × X => F (z.1.val,z.2) :=
    Q.embedding.continuous.comp (f := fun z : Icc r s × X =>
      ((⟨z.1.val,hs z.1.property⟩ : J),z.2)) (by fun_prop)
  have hv : Continuous fun z : Icc r s × X => arrayNorm (U (F (z.1.val,z.2))) :=
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (hU.comp hF)).pow 2)
  have hn := (ProductSlab.slice_norms (fun τ : Icc r s => Q.slice_metric (hs τ.property)) hrs
    (product_form Q hs) hv hp).2.1
  have he : ℓ.slice p U = metricNorm (fun τ : Icc r s => Q.slice_metric (hs τ.property)) p
      fun z => arrayNorm (U (F (z.1.val,z.2))) := funext fun τ => slab_slice h Q hs U p τ
  rw [Leaves.mixed,Leaves.sup,eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
  simp only [enorm_eq_self]
  rw [he]
  exact hn.symm

end Time

end Curvature.Recovery
