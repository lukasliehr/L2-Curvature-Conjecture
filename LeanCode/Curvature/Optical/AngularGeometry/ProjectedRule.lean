import Curvature.Optical.AngularGeometry.TensorRule

/-!
# Orthogonal projection of a metric connection

`st:fm114-1:metric-projection`, first part, in one direction. A metric covariant derivative on a
family of vector spaces is projected orthogonally to a subfamily on which the form is nondegenerate.
The result is the metric rule of `MetricRule`, and so it extends to all tensor powers.
-/

open Module Finset Function Filter
open scoped Matrix Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry

/-- A covariant derivative at x in the direction δ on a family of vector spaces with symmetric
bilinear forms. It obeys the Leibniz rule and the product rule for the forms. -/
structure AmbientRule {B : Type*} {x : B} (δ : Direction x) (V : B → Type*)
    [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)] where
  form : ∀ y, V y →ₗ[ℝ] V y →ₗ[ℝ] ℝ
  symm : ∀ y u w, form y u w = form y w u
  has : (∀ y, V y) → V x → Prop
  unique : ∀ {Y : ∀ y, V y} {a b : V x}, has Y a → has Y b → a = b
  congr : ∀ {Y Z : ∀ y, V y} {a : V x}, has Y a → (∀ᶠ y in δ.near, Z y = Y y) → has Z a
  combine : ∀ {ι : Type} [Fintype ι] {f : ι → B → ℝ} {a : ι → ℝ} {e : ι → ∀ y, V y} {e' : ι → V x},
    (∀ i, δ.has (f i) (a i)) → (∀ i, has (e i) (e' i)) →
      has (fun y => ∑ i, f i y • e i y) (∑ i, (a i • e i x + f i x • e' i))
  metric : ∀ {Y Z : ∀ y, V y} {Y' Z' : V x}, has Y Y' → has Z Z' →
    δ.has (fun y => form y (Y y) (Z y)) (form x Y' (Z x) + form x (Y x) Z')

section Fibre

variable {X : Type*} [AddCommGroup X] [Module ℝ X] (h : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (S : Submodule ℝ X)

/-- The form is nondegenerate on the subspace. -/
def Nondegenerate : Prop := ∀ u ∈ S, (∀ w ∈ S, h u w = 0) → u = 0

variable {h S} (hS : Nondegenerate h S) [FiniteDimensional ℝ S]

/-- The induced form as an isomorphism with the dual space. -/
def inducedFlat : S ≃ₗ[ℝ] Dual ℝ S :=
  LinearMap.linearEquivOfInjective ((h.domRestrict₁₂ S S))
    ((injective_iff_map_eq_zero _).mpr fun u hu => Subtype.ext (hS u u.2 fun w hw =>
      DFunLike.congr_fun hu ⟨w,hw⟩)) Subspace.dual_finrank_eq.symm

theorem inducedFlat_apply (u w : S) : inducedFlat hS u w = h u w := rfl

/-- The orthogonal projection to the subspace. -/
def orthogonalProjection : X →ₗ[ℝ] S :=
  (inducedFlat hS).symm.toLinearMap ∘ₗ h.domRestrict₁₂ ⊤ S ∘ₗ LinearMap.codRestrict ⊤ LinearMap.id
    fun _ => trivial

theorem orthogonalProjection_pair (z : X) (w : S) : h (orthogonalProjection hS z) w = h z w := by
  rw [← inducedFlat_apply hS]
  exact DFunLike.congr_fun ((inducedFlat hS).apply_symm_apply _) w

/-- The projection is the only element of the subspace with orthogonal difference. -/
theorem orthogonalProjection_unique {z : X} {p : S} (hp : ∀ w : S, h (z - p) w = 0) :
    p = orthogonalProjection hS z := by
  apply (inducedFlat hS).injective
  ext w
  rw [inducedFlat_apply,inducedFlat_apply,orthogonalProjection_pair]
  have h := hp w
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at h
  exact h.symm

theorem orthogonalProjection_fix (u : S) : orthogonalProjection hS (u : X) = u :=
  (orthogonalProjection_unique hS fun w => by simp).symm

theorem orthogonalProjection_normal (z : X) (w : S) :
    h (z - orthogonalProjection hS z) w = 0 := by
  rw [map_sub,LinearMap.sub_apply,orthogonalProjection_pair,sub_self]

/-- The matrix of an induced form in a basis is invertible. -/
theorem gram_mul_inv {W ι : Type*} [AddCommGroup W] [Module ℝ W] [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ W) (L : W ≃ₗ[ℝ] Dual ℝ W) (hs : ∀ u w, L u w = L w u) :
    (Matrix.of fun i j => L (b i) (b j)) * (Matrix.of fun i j => L (b i) (b j))⁻¹ = 1 := by
  refine Matrix.mul_nonsing_inv _ (Matrix.isUnit_det_of_right_inverse (B := Matrix.of fun i j =>
    b.dualBasis i (L.symm (b.dualBasis j))) ?_)
  ext i j
  simp only [Matrix.mul_apply,Matrix.of_apply,Matrix.one_apply]
  rw [Tensor.evaluation_sum,hs,LinearEquiv.apply_symm_apply,Basis.dualBasis_apply_self]

/-- The projection in a frame, `π z = ∑ h^{ij} ⟨z,s_j⟩ s_i`. -/
theorem orthogonalProjection_frame {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hs : ∀ u w, h u w = h w u) {s : ι → X} (hl : LinearIndependent ℝ s)
    (hr : Submodule.span ℝ (Set.range s) = S) (z : X) :
    (Matrix.of fun i j => h (s i) (s j)).det ≠ 0 ∧ (orthogonalProjection hS z : X) =
      ∑ i, (∑ j, (Matrix.of fun i j => h (s i) (s j))⁻¹ i j * h z (s j)) • s i := by
  let e (i : ι) : S := ⟨s i,hr ▸ Submodule.subset_span ⟨i,rfl⟩⟩
  have hc : S.subtype ∘ e = s := rfl
  have he : LinearIndependent ℝ e := .of_comp S.subtype (hc ▸ hl)
  have ht : ⊤ ≤ Submodule.span ℝ (Set.range e) := fun u _ => by
    have hu : S.subtype u ∈ (Submodule.span ℝ (Set.range e)).map S.subtype := by
      rw [Submodule.map_span,← Set.range_comp,hc,hr]
      exact u.2
    obtain ⟨w,hw,hwu⟩ := hu
    rwa [← Subtype.ext hwu]
  let b := Basis.mk he ht
  have hb (i : ι) : (b i : X) = s i := by rw [Basis.mk_apply]
  have hg := gram_mul_inv b (inducedFlat hS) (fun u w => hs u w)
  have hG : (Matrix.of fun i j => inducedFlat hS (b i) (b j)) =
      Matrix.of fun i j => h (s i) (s j) := by
    ext i j
    rw [Matrix.of_apply,inducedFlat_apply,hb,hb]
    rfl
  rw [hG] at hg
  refine ⟨fun h₀ => ?_,?_⟩
  · have := congrArg Matrix.det hg
    rw [Matrix.det_mul,h₀,zero_mul,Matrix.det_one] at this
    exact zero_ne_one this
  set G : Matrix ι ι ℝ := Matrix.of fun i j => h (s i) (s j)
  set u := orthogonalProjection hS z
  have hu (j : ι) : h z (s j) = ∑ k, b.repr u k * G k j := by
    rw [← hb,← orthogonalProjection_pair hS]
    change h u (b j) = _
    conv_lhs => rw [← b.sum_repr u]
    simp only [Submodule.coe_sum,Submodule.coe_smul,map_sum,map_smul,LinearMap.sum_apply,
      LinearMap.smul_apply,smul_eq_mul,hb]
    rfl
  have hv (i : ι) : ∑ j, G⁻¹ i j * h z (s j) = b.repr u i := by
    have ht : Gᵀ = G := Matrix.ext fun i j => hs _ _
    have hi (i j : ι) : G⁻¹ i j = G⁻¹ j i := by
      conv_lhs => rw [← ht,← Matrix.transpose_nonsing_inv]
      rfl
    simp only [hu,mul_sum]
    rw [sum_comm]
    have hk (k : ι) :
        ∑ j, G⁻¹ i j * (b.repr u k * G k j) = b.repr u k * if k = i then 1 else 0 := by
      rw [← Matrix.one_apply,← hg,Matrix.mul_apply,mul_sum]
      exact sum_congr rfl fun j _ => by rw [hi i j]; ring
    simp only [hk,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true]
  conv_lhs => rw [← b.sum_repr u]
  simp only [Submodule.coe_sum,Submodule.coe_smul,hb,hv]

end Fibre

section Project

variable {B : Type*} {x : B} {δ : Direction x} {V : B → Type*} [∀ y, AddCommGroup (V y)]
    [∀ y, Module ℝ (V y)]

/-- The projected covariant derivative `D^S Y = π_S D Y` on sections of a subfamily with a local
frame of differentiable sections. -/
def AmbientRule.project (A : AmbientRule δ V) (S : ∀ y, Submodule ℝ (V y))
    [∀ y, FiniteDimensional ℝ (S y)] (hS : ∀ y, Nondegenerate (A.form y) (S y))
    (hf : ∃ (k : ℕ) (s : Fin k → ∀ y, V y) (s' : Fin k → V x), (∀ i, A.has (s i) (s' i)) ∧
      ∀ᶠ y in δ.near, LinearIndependent ℝ (fun i => s i y) ∧
        Submodule.span ℝ (Set.range fun i => s i y) = S y) : MetricRule δ (fun y => S y) where
  flat y := inducedFlat (hS y)
  symm y u w := A.symm y u w
  has Y a := ∃ Y' : V x, A.has (fun y => (Y y : V y)) Y' ∧ orthogonalProjection (hS x) Y' = a
  unique h k := by
    obtain ⟨Y',h,rfl⟩ := h
    obtain ⟨Z',k,rfl⟩ := k
    rw [A.unique h k]
  congr h k := by
    obtain ⟨Y',h,he⟩ := h
    exact ⟨Y',A.congr h (k.mono fun y hy => by rw [hy]),he⟩
  combine {ι _ f a e e'} hf he := by
    choose E hE hp using he
    refine ⟨_,A.congr (A.combine hf hE) (.of_forall fun y => ?_),?_⟩
    · simp only [Submodule.coe_sum,Submodule.coe_smul]
    · simp only [map_sum,map_add,map_smul,hp,orthogonalProjection_fix]
  metric {Y Z Y' Z'} hY hZ := by
    obtain ⟨Y',hY,rfl⟩ := hY
    obtain ⟨Z',hZ,rfl⟩ := hZ
    have h := A.metric hY hZ
    rw [inducedFlat_apply,inducedFlat_apply,orthogonalProjection_pair,A.symm x (Y x),
      orthogonalProjection_pair,A.symm x Z']
    exact h
  frame := by
    classical
    obtain ⟨k,s,s',hs,hb⟩ := hf
    let e (i : Fin k) (y : B) : S y := if h : s i y ∈ S y then ⟨s i y,h⟩ else 0
    have he : ∀ᶠ y in δ.near, ∀ i, (e i y : V y) = s i y := hb.mono fun y hy i => by
      have hm : s i y ∈ S y := hy.2 ▸ Submodule.subset_span ⟨i,rfl⟩
      change ((if h : s i y ∈ S y then (⟨s i y,h⟩ : S y) else 0 : S y) : V y) = s i y
      rw [dif_pos hm]
    refine ⟨k,e,fun i => orthogonalProjection (hS x) (s' i),fun i => ⟨s' i,A.congr (hs i)
      (he.mono fun y hy => hy i),rfl⟩,(he.and hb).mono fun y hy => ?_⟩
    have hc : (S y).subtype ∘ (fun i => e i y) = fun i => s i y := funext hy.1
    refine ⟨.of_comp (S y).subtype (hc ▸ hy.2.1),fun u _ => ?_⟩
    have hu : (S y).subtype u ∈ (Submodule.span ℝ (Set.range fun i => e i y)).map
        (S y).subtype := by
      rw [Submodule.map_span,← Set.range_comp,hc,hy.2.2]
      exact u.2
    obtain ⟨w,hw,hwu⟩ := hu
    rwa [← Subtype.ext hwu]

end Project

end Curvature.Optical.AngularGeometry
