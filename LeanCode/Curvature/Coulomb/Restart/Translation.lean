import Curvature.Coulomb.Restart.Gauge
import Curvature.Extension.Classical.Translation.Weak

/-!
# Translations of the coordinate spaces

For Lemma `st:fd043-1:window-implicit`. The translation `τ_z f = f(· + z)` is isometric on `L²`,
on `H¹(dx)` and on the class `X`, commutes with weak derivatives and is strongly continuous. It
preserves the orthogonal complement of the test gradients and acts on the continuous
representatives.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Shift

open Harmonic (X)
open Elliptic (H1 Form L2Field WeakGradient)
open Sobolev (HasWeakDeriv axis)
open Sobolev.Homogeneous (gradientClosure)
open Extension.Classical (translated_weak)
open Connection.Buffer (H join)
open Weighted (JetIndex)
open Window (graphEquiv graphEquiv_value)

section Class

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The translation `f ↦ f(· + z)` on `L²`. -/
def shiftL (z : X) : L2Field W →ₗᵢ[ℝ] L2Field W :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_add_right volume z)

theorem shiftL_ae (z : X) (f : L2Field W) : ⇑(shiftL z f) =ᵐ[volume] fun x => f (x + z) :=
  Lp.coeFn_compMeasurePreserving _ _

theorem ae_shift {A : Type*} {f g : X → A} (h : f =ᵐ[volume] g) (z : X) :
    (fun x => f (x + z)) =ᵐ[volume] fun x => g (x + z) :=
  (measurePreserving_add_right volume z).quasiMeasurePreserving.ae_eq_comp h

theorem ae_shift_all {p : X → Prop} (h : ∀ᵐ x, p x) (z : X) : ∀ᵐ x, p (x + z) :=
  (measurePreserving_add_right volume z).quasiMeasurePreserving.ae h

theorem shiftL_of {f : L2Field W} {g : X → W} (h : ⇑f =ᵐ[volume] g) (z : X) :
    ⇑(shiftL z f) =ᵐ[volume] fun x => g (x + z) :=
  (shiftL_ae z f).trans (ae_shift h z)

theorem shiftL_shiftL (y z : X) (f : L2Field W) : shiftL y (shiftL z f) = shiftL (y + z) f := by
  refine Lp.ext ((shiftL_of (shiftL_ae z f) y).trans ?_)
  filter_upwards [shiftL_ae (y + z) f] with x hx
  rw [hx, add_assoc]

theorem shiftL_zero (f : L2Field W) : shiftL 0 f = f := by
  refine Lp.ext ((shiftL_ae 0 f).trans (.of_forall fun x => ?_))
  change f (x + 0) = f x
  rw [add_zero]

theorem shiftL_neg (z : X) (f : L2Field W) : shiftL z (shiftL (-z) f) = f := by
  rw [shiftL_shiftL, add_neg_cancel, shiftL_zero]

theorem shiftL_continuous (f : L2Field W) : Continuous fun z : X => shiftL z f := by
  let tr := (⟨fun z : X × X => z.2 + z.1, by fun_prop⟩ : C(X × X, X)).curry
  exact (continuous_const (y := f)).compMeasurePreservingLp tr.continuous
    (fun z => measurePreserving_add_right volume z) ENNReal.ofNat_ne_top

theorem shiftL_inner (z : X) (f g : L2Field W) : ⟪shiftL z f, g⟫ = ⟪f, shiftL (-z) g⟫ := by
  conv_lhs => rw [← shiftL_neg z g]
  exact LinearIsometry.inner_map_map (𝕜 := ℝ) (E := L2Field W) (E' := L2Field W) (shiftL z) _ _

end Class

section Abstract

variable {T P Q₁ Q₂ : Type*} [TopologicalSpace T] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q₁] [NormedSpace ℝ Q₁] [NormedAddCommGroup Q₂] [NormedSpace ℝ Q₂]

/-- Continuity in a space whose norm is the sum of the norms of two components. -/
theorem continuous_components (g : P →L[ℝ] Q₁) (h : P →L[ℝ] Q₂)
    (hn : ∀ v, ‖v‖ = ‖g v‖ + ‖h v‖) {s : T → P} (h₁ : Continuous fun t => g (s t))
    (h₂ : Continuous fun t => h (s t)) : Continuous s := by
  refine continuous_iff_continuousAt.mpr fun t₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have ha := (tendsto_iff_norm_sub_tendsto_zero.mp (h₁.tendsto t₀)).add
    (tendsto_iff_norm_sub_tendsto_zero.mp (h₂.tendsto t₀))
  rw [add_zero] at ha
  refine ha.congr fun t => ?_
  rw [hn, map_sub, map_sub]

/-- A strongly continuous family of isometries is jointly continuous. -/
theorem isometry_tendsto {ι : Type*} {l : Filter ι} (σ : T → P →ₗᵢ[ℝ] P)
    (hσ : ∀ v, Continuous fun z => σ z v) {z : ι → T} {z₀ : T}
    {v : ι → P} {v₀ : P} (hz : Tendsto z l (𝓝 z₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun i => σ (z i) (v i)) l (𝓝 (σ z₀ v₀)) := by
  have h₁ : Tendsto (fun i => σ (z i) (v i - v₀)) l (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    exact (tendsto_iff_norm_sub_tendsto_zero.mp hv).congr fun i => ((σ (z i)).norm_map _).symm
  have h₂ := h₁.add (((hσ v₀).tendsto z₀).comp hz)
  rw [zero_add] at h₂
  refine h₂.congr fun i => ?_
  rw [Function.comp_apply, map_sub, sub_add_cancel]

end Abstract

theorem weak_shift {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {vs : List X}
    {f g : X → W} (h : HasWeakDeriv volume ⊤ vs f g) (z : X) :
    HasWeakDeriv volume ⊤ vs (fun x => f (x + z)) (fun x => g (x + z)) :=
  translated_weak z h

section Graph

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The translation on `Hʳ`. -/
def shiftJ (r : ℕ) (z : X) : H r W →L[ℝ] H r W :=
  (join (r := r) fun α => (shiftL z : L2Field W →ₗᵢ[ℝ] L2Field W).toContinuousLinearMap.comp
    (H.read α)).codRestrict _ fun u => (H.mem_iff _).mpr fun α =>
      HasWeakDeriv.congr (weak_shift (H.weak_partial u α) z)
        (ae_restrict_of_ae (shiftL_ae z (H.value r u)).symm)
          (ae_restrict_of_ae (shiftL_ae z (H.read α u)).symm)

theorem read_shiftJ {r : ℕ} (z : X) (u : H r W) (α : JetIndex r) :
    H.read α (shiftJ r z u) = shiftL z (H.read α u) := rfl

theorem value_shiftJ {r : ℕ} (z : X) (u : H r W) :
    H.value r (shiftJ r z u) = shiftL z (H.value r u) := rfl

/-- The translation on `H¹`. -/
def shiftH (z : X) : H1 ℝ W →L[ℝ] H1 ℝ W :=
  (graphEquiv W).toContinuousLinearMap.comp
    ((shiftJ 1 z).comp (graphEquiv W).symm.toContinuousLinearMap)

theorem shiftH_graph (z : X) (u : H 1 W) :
    shiftH z (graphEquiv W u) = graphEquiv W (shiftJ 1 z u) :=
  congrArg (fun v => graphEquiv W (shiftJ 1 z v)) ((graphEquiv W).symm_apply_apply u)

theorem shiftH_value (z : X) (u : H1 ℝ W) : (shiftH z u).value = shiftL z u.value := by
  obtain ⟨v, rfl⟩ := (graphEquiv W).surjective u
  rw [shiftH_graph, graphEquiv_value, graphEquiv_value]
  exact value_shiftJ z v

end Graph

section Potential

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem gradient_shift {f : X → V} {G : L2Field (Form V)} (h : WeakGradient ⊤ f G) (z : X) :
    WeakGradient ⊤ (fun x => f (x + z)) (shiftL z G) :=
  WeakGradient.congr_top (u := fun x => f (x + z)) (G := fun x => G (x + z))
    ⟨(weak_shift (h.2 0) z).source, fun i => weak_shift (h.2 i) z⟩ .rfl (shiftL_ae z G).symm

/-- Translations of the elements of `X`. -/
theorem exists_shift (z : X) (v : Elliptic.X ℝ V) : ∃ w : Elliptic.X ℝ V,
    w.gradient = shiftL z v.gradient ∧ w.hessian = shiftL z v.hessian ∧
      ⇑w.value =ᵐ[volume] fun x => v.value (x + z) := by
  have hf : MemLp (fun x => v.value (x + z)) 6 volume :=
    (Lp.memLp v.value).comp_measurePreserving (measurePreserving_add_right volume z)
  have hh : Elliptic.WeakHessian ⊤ (fun x => v.value (x + z)) (shiftL z v.hessian) := by
    intro i j
    refine (weak_shift (v.ordered i j) z).congr .rfl ?_
    refine Filter.Eventually.filter_mono (ae_mono Measure.restrict_le_self) ?_
    filter_upwards [shiftL_ae z v.hessian] with x hx
    rw [hx]
  obtain ⟨w, h₁, h₂, h₃⟩ := Elliptic.X.exists_of_weak ℝ hf (Lp.memLp (shiftL z v.gradient))
    (Lp.memLp (shiftL z v.hessian)) (gradient_shift v.weak z) hh
  exact ⟨w, Lp.ext h₂, Lp.ext h₃, h₁⟩

theorem closure_shift (z : X) {G : L2Field (Form V)} (hG : G ∈ gradientClosure ℝ V) :
    shiftL z G ∈ gradientClosure ℝ V := by
  have hle : LinearMap.range (Sobolev.Homogeneous.testGradient ℝ (E := V)) ≤
      (gradientClosure ℝ V).comap (shiftL z).toLinearMap := by
    rintro _ ⟨φ, rfl⟩
    obtain ⟨w, hw, -, -⟩ := exists_shift z (Elliptic.X.test ℝ φ)
    have e : (Elliptic.X.test ℝ φ).gradient = Sobolev.Homogeneous.testGradient ℝ φ := rfl
    change shiftL z (Sobolev.Homogeneous.testGradient ℝ φ) ∈ gradientClosure ℝ V
    rw [← e, ← hw]
    exact w.base.property
  exact Submodule.topologicalClosure_minimal _ hle
    ((Submodule.isClosed_topologicalClosure _).preimage (shiftL z).continuous) hG

theorem orthogonal_shift (z : X) {G : L2Field (Form V)} (hG : G ∈ (gradientClosure ℝ V)ᗮ) :
    shiftL z G ∈ (gradientClosure ℝ V)ᗮ := by
  refine (Submodule.mem_orthogonal' _ _).mpr fun u hu => ?_
  rw [shiftL_inner]
  exact (Submodule.mem_orthogonal' _ _).mp hG _ (closure_shift (-z) hu)

/-- The translation on `X`. -/
def shiftX (z : X) : Elliptic.X ℝ V →ₗᵢ[ℝ] Elliptic.X ℝ V where
  toFun v := (exists_shift z v).choose
  map_add' u v := gradient_ext (by
    rw [(exists_shift z (u + v)).choose_spec.1, gradient_add_X, gradient_add_X, map_add,
      (exists_shift z u).choose_spec.1, (exists_shift z v).choose_spec.1])
  map_smul' c v := gradient_ext (by
    rw [RingHom.id_apply, (exists_shift z (c • v)).choose_spec.1, gradient_smul_X,
      gradient_smul_X, map_smul, (exists_shift z v).choose_spec.1])
  norm_map' v := by
    refine (Elliptic.X.norm_eq _).trans ((congrArg₂ (· + ·) ?_ ?_).trans
      (Elliptic.X.norm_eq v).symm)
    · exact (congrArg norm (exists_shift z v).choose_spec.1).trans ((shiftL z).norm_map _)
    · exact (congrArg norm (exists_shift z v).choose_spec.2.1).trans ((shiftL z).norm_map _)

theorem shiftX_gradient (z : X) (v : Elliptic.X ℝ V) :
    (shiftX z v).gradient = shiftL z v.gradient := (exists_shift z v).choose_spec.1

theorem shiftX_hessian (z : X) (v : Elliptic.X ℝ V) :
    (shiftX z v).hessian = shiftL z v.hessian := (exists_shift z v).choose_spec.2.1

theorem shiftX_value (z : X) (v : Elliptic.X ℝ V) :
    ⇑(shiftX z v).value =ᵐ[volume] fun x => v.value (x + z) :=
  (exists_shift z v).choose_spec.2.2

/-- The continuous representatives are translated at every point. -/
theorem shiftX_representative (z : X) (v : Elliptic.X ℝ V) (x : X) :
    (shiftX z v).representative x = v.representative (x + z) := by
  have hc : Continuous fun x => v.representative (x + z) :=
    v.continuous_representative.comp (continuous_id.add continuous_const)
  have he : (shiftX z v).representative =ᵐ[volume] fun x => v.representative (x + z) :=
    (shiftX z v).representative_ae.trans ((shiftX_value z v).trans
      (ae_shift v.representative_ae z).symm)
  exact congrFun (((shiftX z v).continuous_representative.ae_eq_iff_eq volume hc).mp he) x

theorem dX_shift (z : X) (v : Elliptic.X ℝ V) : dX V (shiftX z v) = shiftH z (dX V v) :=
  H1.ext ((shiftX_gradient z v).trans (shiftH_value z (dX V v)).symm)

theorem shiftX_shiftX (y z : X) (v : Elliptic.X ℝ V) :
    shiftX y (shiftX z v) = shiftX (y + z) v := gradient_ext (by
  rw [shiftX_gradient, shiftX_gradient, shiftX_gradient, shiftL_shiftL])

theorem shiftX_zero (v : Elliptic.X ℝ V) : shiftX 0 v = v := gradient_ext (by
  rw [shiftX_gradient, shiftL_zero])

theorem shiftX_neg (z : X) (v : Elliptic.X ℝ V) : shiftX (-z) (shiftX z v) = v := by
  rw [shiftX_shiftX, neg_add_cancel, shiftX_zero]

/-- The translation of a fixed element of `X` is continuous. -/
theorem shiftX_continuous (v : Elliptic.X ℝ V) : Continuous fun z : X => shiftX z v :=
  continuous_components (P := Elliptic.X ℝ V) (Elliptic.X.gradientL ℝ V) (Elliptic.X.hessianL ℝ V)
    Elliptic.X.norm_eq ((shiftL_continuous v.gradient).congr fun z => (shiftX_gradient z v).symm)
      ((shiftL_continuous v.hessian).congr fun z => (shiftX_hessian z v).symm)

/-- Joint continuity of the translation. -/
theorem shiftX_tendsto {ι : Type*} {l : Filter ι} {z : ι → X} {z₀ : X} {v : ι → Elliptic.X ℝ V}
    {v₀ : Elliptic.X ℝ V} (hz : Tendsto z l (𝓝 z₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun i => shiftX (z i) (v i)) l (𝓝 (shiftX z₀ v₀)) :=
  isometry_tendsto (P := Elliptic.X ℝ V) shiftX shiftX_continuous hz hv

end Potential
end Curvature.Coulomb.Shift
