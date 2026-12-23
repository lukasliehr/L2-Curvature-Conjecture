import Curvature.Coulomb.Window.Transport
import Curvature.Geometry.Background.Manifold
import Curvature.Geometry.LocalInverse

/-!
# The connection in normal coordinates

Last assertion of `st:coulomb:transport`. A normal chart `(s,x)` has `∂_s = n T`. The coordinate
fields are pullbacks of constant fields, so they are smooth and commute. The derivative formula
for the field `n T` then contains no bracket term and gives `∂_s Γ_{ab,i}`.
-/

open Filter Module Set Manifold IsManifold VectorField
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coulomb.Transport

open Chart
open Cartan (VectorSmoothOn)
open Connection (Setting)

local notation "P" => ℝ × Harmonic.X

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {t : M → ℝ} {O : Set M}
    {χ : OpenPartialHomeomorph M P} {n : P → ℝ} {p : M}

/-- A chart of the ambient manifold with values in `ℝ × ℝ³`, smooth in both directions. -/
structure SmoothChart (I : ModelWithCorners ℝ E H) (χ : OpenPartialHomeomorph M P) : Prop where
  smooth : ContMDiffOn I 𝓘(ℝ,P) ∞ χ χ.source
  smooth_symm : ContMDiffOn 𝓘(ℝ,P) I ∞ χ.symm χ.target

/-- The coordinate field with constant components `v` in the chart `χ`. -/
def field (I : ModelWithCorners ℝ E H) (χ : OpenPartialHomeomorph M P) (v : P) (q : M) :
    TangentSpace I q := mpullback I 𝓘(ℝ,P) χ (fun _ => v) q

namespace SmoothChart

variable (hχ : SmoothChart I χ)
include hχ

theorem mdifferentiable : χ.MDifferentiable I 𝓘(ℝ,P) :=
  ⟨hχ.smooth.mdifferentiableOn (by simp),hχ.smooth_symm.mdifferentiableOn (by simp)⟩

/-- The field `field I χ v` is the derivative of the inverse chart in the direction `v`. -/
theorem field_apply {z : P} (hz : z ∈ χ.target) (v : P) :
    field I χ v (χ.symm z) = mfderiv 𝓘(ℝ,P) I χ.symm z v := by
  have hd := hχ.mdifferentiable
  have h₁ := hd.comp_symm_deriv hz
  have h₂ := hd.symm_comp_deriv (χ.map_target hz)
  rw [χ.right_inv hz] at h₂
  have he : (mfderiv I 𝓘(ℝ,P) χ (χ.symm z)).inverse = mfderiv 𝓘(ℝ,P) I χ.symm z :=
    ContinuousLinearMap.inverse_eq h₁ h₂
  exact congrArg (fun L => L v) he

/-- Coordinate fields commute. -/
theorem field_bracket [CompleteSpace E] [IsManifold I ∞ M] (hp : p ∈ χ.source) (v w : P) :
    mlieBracket I (field I χ v) (field I χ w) p = 0 := by
  have hc (u : P) : MDifferentiableAt 𝓘(ℝ,P) 𝓘(ℝ,P).tangent
      (fun q : P => (⟨q,u⟩ : TangentBundle 𝓘(ℝ,P) P)) (χ p) :=
    (contMDiffAt_vectorSpace_iff_contDiffAt (n := 1) |>.mpr contDiffAt_const).mdifferentiableAt
      one_ne_zero
  letI : IsManifold I 2 M :=
    IsManifold.of_le (n := ∞) (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hb := GeometryBackground.bracket_pullback (I := I) (hc v) (hc w)
    ((hχ.smooth.contMDiffAt (χ.open_source.mem_nhds hp)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
  have hz : mlieBracket 𝓘(ℝ,P) (fun _ : P => v) (fun _ => w) (χ p) = 0 := by
    rw [GeometryBackground.model_bracket,fderiv_const_apply,fderiv_const_apply]
    exact sub_self (0 : P)
  refine hb.symm.trans ?_
  rw [mpullback,hz]
  exact map_zero _

/-- Coordinate fields are smooth. -/
theorem field_smooth [CompleteSpace E] [IsManifold I ∞ M] (v : P) :
    VectorSmoothOn I (field I χ v) χ.source := by
  intro p hp a ha
  let ψ (z : P) : E := extChartAt I a (χ.symm z)
  let Z : Set P := χ.target ∩ χ.symm ⁻¹' (extChartAt I a).source
  have hZ : IsOpen Z := χ.isOpen_inter_preimage_symm (isOpen_extChartAt_source a)
  have hm : χ p ∈ Z := ⟨χ.map_source hp,by rwa [mem_preimage,χ.left_inv hp]⟩
  have hψ : ContDiffOn ℝ ∞ ψ Z := by
    apply contMDiffOn_iff_contDiffOn.mp
    refine (contMDiffOn_extChartAt (I := I) (x := a)).comp
      (hχ.smooth_symm.mono inter_subset_left) ?_
    intro z hz
    rw [← extChartAt_source I]
    exact hz.2
  have hd (z : P) (hz : z ∈ Z) :
      fderiv ℝ ψ z = (chartD I a (χ.symm z)).comp (mfderiv 𝓘(ℝ,P) I χ.symm z) := by
    rw [← mfderiv_eq_fderiv]
    apply mfderiv_comp z
    · apply mdifferentiableAt_extChartAt
      rw [← extChartAt_source I]
      exact hz.2
    · exact hχ.mdifferentiable.mdifferentiableAt_symm hz.1
  have hi : (mfderiv 𝓘(ℝ,P) I χ.symm (χ p)).IsInvertible :=
    ⟨hχ.mdifferentiable.symm.mfderiv hm.1,rfl⟩
  obtain ⟨L,hL⟩ := (chartD_invertible I hm.2).comp hi
  obtain ⟨e,he,hs,hsub,_,hesymm⟩ := smoothLocalInverse hZ hm hψ (by simp)
    (L := L) ((hd _ hm).trans hL.symm)
  have hep : extChartAt I a p ∈ e.target := by
    have h := e.map_source hs
    rwa [he,show ψ (χ p) = extChartAt I a p from
      congrArg (extChartAt I a) (χ.left_inv hp)] at h
  refine ⟨fun y => fderiv ℝ ψ (e.symm y) v,e.target,e.open_target,hep,
    (((hψ.fderiv_of_isOpen hZ (by simp)).comp hesymm fun y hy =>
      hsub (e.map_target hy)).clm_apply contDiffOn_const),?_⟩
  rintro y ⟨-,hy⟩
  have hz := hsub (e.map_target hy)
  have hey : extChartAt I a (χ.symm (e.symm y)) = y := by
    change ψ (e.symm y) = y
    rw [← he]
    exact e.right_inv hy
  dsimp only
  rw [hd _ hz]
  conv_rhs => rw [← hey]
  rw [vectorEntry_apply hz.2,hχ.field_apply hz.1]
  rfl

end SmoothChart

/-- A normal chart `(s,x)` in the open set `O`. The first coordinate is the leaf parameter and
`∂_s = n T` with `n > 0`. -/
structure NormalChart (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (t : M → ℝ)
    (O : Set M) (χ : OpenPartialHomeomorph M P) (n : P → ℝ) : Prop
    extends SmoothChart I χ where
  source : χ.source ⊆ O
  leaf : ∀ z ∈ χ.target, t (χ.symm z) = z.1
  pos : ∀ z ∈ χ.target, 0 < n z
  normal : ∀ z ∈ χ.target,
    mfderiv 𝓘(ℝ,P) I χ.symm z ((1 : ℝ),(0 : Harmonic.X)) = n z • Curvature.normal I g t (χ.symm z)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem scalar_differentiable [IsManifold I 1 M] {f : M → ℝ} (hf : ScalarSmoothOn I f O)
    (hp : p ∈ O) : MDifferentiableAt I 𝓘(ℝ,ℝ) f p := by
  have hs := mem_extChartAt_source (I := I) p
  obtain ⟨τ,D,B⟩ := hf p hp p hs
  have hτ := ((B.smooth.contDiffAt (B.isOpen.mem_nhds B.mem)).differentiableAt
    (by simp)).mdifferentiableAt
  apply (hτ.comp p (mdifferentiableAt_extChartAt (mem_chart_source H p))).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := I) p,
    (continuousAt_extChartAt (I := I) p).preimage_mem_nhds (B.isOpen.mem_nhds B.mem)] with y hy hD
  exact (B.agrees _ hy hD).symm

/-- The factor `n` of a normal chart is the lapse of the clock. -/
theorem NormalChart.lapse_eq (C : Setting I g t) (hχ : NormalChart I g t O χ n) {z : P}
    (hz : z ∈ χ.target) : n z = lapse I g t (χ.symm z) := by
  have he : (t ∘ χ.symm) =ᶠ[𝓝 z] Prod.fst := by
    filter_upwards [χ.open_target.mem_nhds hz] with y hy using hχ.leaf y hy
  have hd : (mfderiv I 𝓘(ℝ,ℝ) t (χ.symm z)).comp (mfderiv 𝓘(ℝ,P) I χ.symm z) =
      ContinuousLinearMap.fst ℝ ℝ Harmonic.X := by
    rw [← mfderiv_comp z (SmoothScalar.mdifferentiable C.clock _)
      (hχ.toSmoothChart.mdifferentiable.mdifferentiableAt_symm hz),he.mfderiv_eq,mfderiv_eq_fderiv]
    exact fderiv_fst
  have h₁ : mvfderiv I t (χ.symm z) (n z • Curvature.normal I g t (χ.symm z)) = 1 := by
    rw [← hχ.normal z hz]
    exact congrArg (fun L : P →L[ℝ] ℝ => L ((1 : ℝ),(0 : Harmonic.X))) hd
  have h₂ := C.metric.normalVelocity_clock (C.timelike (χ.symm z))
  rw [normalVelocity,map_smul,smul_eq_mul] at h₂
  rw [map_smul,smul_eq_mul] at h₁
  have hne : mvfderiv I t (χ.symm z) (Curvature.normal I g t (χ.symm z)) ≠ 0 :=
    fun h0 => by rw [h0,mul_zero] at h₂; exact zero_ne_one h₂
  exact mul_right_cancel₀ hne (h₁.trans h₂.symm)

namespace FermiFrame

variable {C : Setting I g t} {F : Fin 3 → ∀ q : M, TangentSpace I q}

theorem mono (h : FermiFrame C O F) {O' : Set M} (ho : IsOpen O') (hs : O' ⊆ O) :
    FermiFrame C O' F :=
  ⟨ho,fun i p hp => h.smooth i p (hs hp),fun q hq => h.adapted q (hs hq),
    fun q hq => h.orthonormal q (hs hq),fun q hq => h.fermi q (hs hq)⟩

/-- In a normal chart `∂_s Γ_ab(X)` is the lapse times the Lie derivative, where
`X = ∂χ⁻¹(0,u)`. The choice `u = e_i` is the coordinate field `∂_{x^i}`. -/
theorem coordinate (h : FermiFrame C O F) (hχ : NormalChart I g t O χ n) {s : ℝ} {x : Harmonic.X}
    (hz : (s,x) ∈ χ.target) (u : Harmonic.X) (a b : Fin 3) :
    let X (σ : ℝ) := mfderiv 𝓘(ℝ,P) I χ.symm (σ,x) ((0 : ℝ),u)
    let p := χ.symm (s,x)
    HasDerivAt (fun σ => form C F (χ.symm (σ,x)) (X σ) a b)
      (n (s,x) * (g p (C.metric.mixed p (normal I g t p) (X s) (F b p)) (F a p) +
        g p (C.acceleration p) (F a p) * C.second p (X s) (F b p) -
        g p (C.acceleration p) (F b p) * C.second p (X s) (F a p))) s := by
  intro X p
  letI := FiniteDimensional.complete ℝ E
  have hs := hχ.toSmoothChart
  have hp : p ∈ χ.source := χ.map_target hz
  have hq : χ p = (s,x) := χ.right_inv hz
  have hF := h.mono χ.open_source hχ.source
  have hS := hs.field_smooth ((1 : ℝ),(0 : Harmonic.X))
  have hY := hs.field_smooth ((0 : ℝ),u)
  have hφ (q : M) (hq : q ∈ χ.source) :
      field I χ ((1 : ℝ),(0 : Harmonic.X)) q = n (χ q) • normal I g t q := by
    have hx := hχ.normal (χ q) (χ.map_source hq)
    rw [← hs.field_apply (χ.map_source hq),χ.left_inv hq] at hx
    exact hx
  have ht := hF.transport hS hY hφ hp a b
  rw [hs.field_bracket hp,map_zero,Matrix.zero_apply,sub_zero,hq,hs.field_apply hz,
    hs.field_apply hz] at ht
  have hf := (scalar_differentiable (hF.form_smooth hY a b) hp).hasMFDerivAt
  have hc := (hs.mdifferentiable.mdifferentiableAt_symm hz).hasMFDerivAt
  have hd := (hf.comp (s,x) hc).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))
  refine (hd.congr_deriv ht).congr_of_eventuallyEq ?_
  have hm : ContinuousAt (fun σ : ℝ => (σ,x)) s := by fun_prop
  filter_upwards [hm.preimage_mem_nhds (χ.open_target.mem_nhds hz)] with σ hσ
  change form C F (χ.symm (σ,x)) (X σ) a b = form C F (χ.symm (σ,x)) (field I χ (0,u) _) a b
  rw [hs.field_apply hσ]

end FermiFrame
end Curvature.Coulomb.Transport
