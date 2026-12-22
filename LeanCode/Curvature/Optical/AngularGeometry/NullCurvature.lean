import Curvature.Optical.AngularGeometry.NullAlgebra
import Curvature.Optical.ScreenAlgebra
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Projected angular curvature variation

`st:a16-null-curvature:angular`. At a fixed point the curvature is a fixed four-linear
form, and the projected extensions of `α` and `β` are smooth functions of the normal
`N`. Their derivative in a direction `W ⊥ N` has the four slot terms evaluated in
`NullAlgebra`, and the chain rule applies to every smooth family of normals.
-/

open Module Set
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.AngularGeometry.NullCurvature

open Chart (Form)
open Bel (value volume)
open Bel.Null (Index Vector Square axis outgoing incoming vectorSq squareSq)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The projection `X + g(X,T)T - g(X,N)N`. On `T^⊥` it is the orthogonal projection
onto the plane normal to `N`. -/
def screen (G : Form V) (T N : V) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V + (G.flip T).smulRight T - (G.flip N).smulRight N

theorem screen_apply (G : Form V) (T N X : V) :
    screen G T N X = X + G X T • T - G X N • N := rfl

theorem screen_fix {G : Form V} {T N X : V} (hT : G X T = 0) (hN : G X N = 0) :
    screen G T N X = X := by simp [screen_apply,hT,hN]

variable [FiniteDimensional ℝ V]

/-- A continuous four-linear form in the tensor convention of the curvature table. -/
def tensorOf (M : V [×4]→L[ℝ] ℝ) : Tensor V 0 4 :=
  (Tensor.covariantEquiv V 4).symm M.toMultilinearMap

theorem value_tensorOf (M : V [×4]→L[ℝ] ℝ) (x y z w : V) :
    value (tensorOf M) x y z w = M ![x,y,z,w] := by
  rw [value,tensorOf,LinearEquiv.apply_symm_apply]
  rfl

/-- The extended `α` of the family of normals, `R(L,ΠX,L,ΠY)`. -/
def extAlpha (F : Tensor V 0 4) (G : Form V) (T X Y N : V) : ℝ :=
  value F (T+N) (screen G T N X) (T+N) (screen G T N Y)

/-- The extended `β` of the family of normals, `½R(ΠX,L,B,L)`. -/
def extBeta (F : Tensor V 0 4) (G : Form V) (T X N : V) : ℝ :=
  (1/2) * value F (screen G T N X) (T+N) (T-N) (T+N)

omit [FiniteDimensional ℝ V] in
private theorem has_screen (G : Form V) (T X N : V) (hN : G X N = 0) :
    ∃ D : V →L[ℝ] V, HasFDerivAt (fun n => screen G T n X) D N ∧ ∀ W, D W = -(G X W) • N := by
  have h := ((G X).hasFDerivAt (x := N)).smul (hasFDerivAt_id (𝕜 := ℝ) N)
  refine ⟨_,(hasFDerivAt_const (X + G X T • T) N).sub h,fun W => ?_⟩
  simp [hN]

private theorem has_four (M : V [×4]→L[ℝ] ℝ) {f : Fin 4 → V → V} {f' : Fin 4 → V →L[ℝ] V} {N : V}
    (h : ∀ i, HasFDerivAt (f i) (f' i) N) :
    ∃ D : V →L[ℝ] ℝ, HasFDerivAt (fun n => value (tensorOf M) (f 0 n) (f 1 n) (f 2 n) (f 3 n)) D N ∧
      ∀ W, D W = value (tensorOf M) (f' 0 W) (f 1 N) (f 2 N) (f 3 N) +
        value (tensorOf M) (f 0 N) (f' 1 W) (f 2 N) (f 3 N) +
        value (tensorOf M) (f 0 N) (f 1 N) (f' 2 W) (f 3 N) +
        value (tensorOf M) (f 0 N) (f 1 N) (f 2 N) (f' 3 W) := by
  have he (n : V) : ![f 0 n,f 1 n,f 2 n,f 3 n] = fun i => f i n := by
    funext i
    fin_cases i <;> rfl
  have hd := HasFDerivAt.multilinear_comp (f := M) h
  have h0 (x : V) : Function.update (fun j => f j N) 0 x = ![x,f 1 N,f 2 N,f 3 N] := by
    funext i
    fin_cases i <;> rfl
  have h1 (x : V) : Function.update (fun j => f j N) 1 x = ![f 0 N,x,f 2 N,f 3 N] := by
    funext i
    fin_cases i <;> rfl
  have h2 (x : V) : Function.update (fun j => f j N) 2 x = ![f 0 N,f 1 N,x,f 3 N] := by
    funext i
    fin_cases i <;> rfl
  have h3 (x : V) : Function.update (fun j => f j N) 3 x = ![f 0 N,f 1 N,f 2 N,x] := by
    funext i
    fin_cases i <;> rfl
  refine ⟨_,hd.congr_of_eventuallyEq (.of_forall fun n => ?_),fun W => ?_⟩
  · exact (value_tensorOf M _ _ _ _).trans (congrArg M (he n))
  · rw [Fin.sum_univ_four]
    simp only [add_apply,ContinuousLinearMap.comp_apply,
      ContinuousMultilinearMap.toContinuousLinearMap_apply,value_tensorOf,h0,h1,h2,h3]

/-- The slot derivatives of the extended `α` at horizontal arguments. -/
theorem hasFDerivAt_alpha (M : V [×4]→L[ℝ] ℝ) {G : Form V} {T X Y N : V}
    (hXT : G X T = 0) (hYT : G Y T = 0) (hX : G X N = 0) (hY : G Y N = 0) :
    ∃ D : V →L[ℝ] ℝ, HasFDerivAt (extAlpha (tensorOf M) G T X Y) D N ∧ ∀ W, D W =
      slotsAlpha (tensorOf M) N (T+N) W X Y (G X W) (G Y W) := by
  obtain ⟨A,hA,hA'⟩ := has_screen G T X N hX
  obtain ⟨C,hC,hC'⟩ := has_screen G T Y N hY
  have hL := (hasFDerivAt_id (𝕜 := ℝ) N).const_add T
  obtain ⟨D,hD,hD'⟩ := has_four M (N := N)
    (f := ![fun n => T+n,fun n => screen G T n X,fun n => T+n,fun n => screen G T n Y])
    (f' := ![ContinuousLinearMap.id ℝ V,A,ContinuousLinearMap.id ℝ V,C])
    (by intro i; fin_cases i; exacts [hL,hA,hL,hC])
  refine ⟨D,hD,fun W => (hD' W).trans ?_⟩
  change value (tensorOf M) W (screen G T N X) (T+N) (screen G T N Y) +
    value (tensorOf M) (T+N) (A W) (T+N) (screen G T N Y) +
    value (tensorOf M) (T+N) (screen G T N X) W (screen G T N Y) +
    value (tensorOf M) (T+N) (screen G T N X) (T+N) (C W) = _
  rw [hA',hC',screen_fix hXT hX,screen_fix hYT hY,value_smul1,value_smul3,slotsAlpha]
  ring

/-- The slot derivatives of the extended `β` at a horizontal argument. -/
theorem hasFDerivAt_beta (M : V [×4]→L[ℝ] ℝ) {G : Form V} {T X N : V}
    (hXT : G X T = 0) (hX : G X N = 0) :
    ∃ D : V →L[ℝ] ℝ, HasFDerivAt (extBeta (tensorOf M) G T X) D N ∧ ∀ W, D W =
      slotsBeta (tensorOf M) N (T+N) (T-N) W X (G X W) := by
  obtain ⟨A,hA,hA'⟩ := has_screen G T X N hX
  have hL := (hasFDerivAt_id (𝕜 := ℝ) N).const_add T
  have hB := (hasFDerivAt_id (𝕜 := ℝ) N).const_sub T
  obtain ⟨D,hD,hD'⟩ := has_four M (N := N)
    (f := ![fun n => screen G T n X,fun n => T+n,fun n => T-n,fun n => T+n])
    (f' := ![A,ContinuousLinearMap.id ℝ V,-ContinuousLinearMap.id ℝ V,ContinuousLinearMap.id ℝ V])
    (by intro i; fin_cases i; exacts [hA,hL,hB,hL])
  refine ⟨(1/2 : ℝ) • D,hD.const_mul (1/2),fun W => ?_⟩
  rw [smul_apply,smul_eq_mul,hD' W]
  change (1/2) * (value (tensorOf M) (A W) (T+N) (T-N) (T+N) +
    value (tensorOf M) (screen G T N X) W (T-N) (T+N) +
    value (tensorOf M) (screen G T N X) (T+N) (-W) (T+N) +
    value (tensorOf M) (screen G T N X) (T+N) (T-N) W) = _
  have hn : (-W : V) = (-1:ℝ) • W := by simp
  rw [hA',screen_fix hXT hX,value_smul0,hn,value_smul2,slotsBeta]
  ring

/-! ### The variation for a smooth family of normals -/

variable {G : Form V} {L : V ≃ₗ[ℝ] Dual ℝ V} {o : Orientation ℝ V Slot} {b : Basis Slot ℝ V}

omit [FiniteDimensional ℝ V] in
/-- A horizontal vector is the combination of its two screen components. -/
theorem vector_eq (hG : L.toLinearMap = G.toBilinForm)
    (hb : Observer.LorentzFrame L.toLinearMap b 0) {W : V} (hT : G W (b 0) = 0)
    (hN : G W (b 3) = 0) : W = vector b fun a => G W (axis b a) := by
  have hg (i j : Slot) : G (b i) (b j) = if i = j then (if i = 0 then -1 else 1) else 0 := by
    have h := hb i j
    rwa [hG] at h
  have hr := b.sum_repr W
  rw [Fin.sum_univ_four] at hr
  have h (j : Slot) : G W (b j) = b.repr W j * (if j = 0 then -1 else 1) := by
    conv_lhs => rw [← hr]
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hg]
    fin_cases j <;> simp
  have h0 : b.repr W 0 = 0 := by simpa [hT] using h 0
  have h3 : b.repr W 3 = 0 := by simpa [hN] using (h 3).symm
  have h1 : b.repr W 1 = G W (axis b 0) := by simpa [axis] using (h 1).symm
  have h2 : b.repr W 2 = G W (axis b 1) := by simpa [axis] using (h 2).symm
  rw [h0,h3,h1,h2,zero_smul,zero_smul,zero_add,add_zero] at hr
  exact hr.symm

omit [FiniteDimensional ℝ V] in
private theorem frame_pair (hG : L.toLinearMap = G.toBilinForm)
    (hb : Observer.LorentzFrame L.toLinearMap b 0) (a : Index) :
    G (axis b a) (b 0) = 0 ∧ G (axis b a) (b 3) = 0 := by
  have hg (i j : Slot) : G (b i) (b j) = if i = j then (if i = 0 then -1 else 1) else 0 := by
    have h := hb i j
    rwa [hG] at h
  constructor
  · rw [axis,hg]
    fin_cases a <;> rfl
  · rw [axis,hg]
    fin_cases a <;> rfl

/-- The two rows at a fixed point, as derivatives in the normal. -/
theorem rows (M : V [×4]→L[ℝ] ℝ) (hw : Bel.IsWeyl L (tensorOf M))
    (hG : L.toLinearMap = G.toBilinForm) (hs : ∀ X Y, G X Y = G Y X)
    (hb : Observer.LorentzFrame L.toLinearMap b 0) (ho : b.orientation = o) :
    (∀ a c, ∃ D : V →L[ℝ] ℝ,
      HasFDerivAt (extAlpha (tensorOf M) G (b 0) (axis b a) (axis b c)) D (b 3) ∧
      ∀ W, G W (b 0) = 0 → G W (b 3) = 0 → D W =
        rowAlpha (fun a => G W (axis b a)) (Bel.Null.beta b (tensorOf M)) a c) ∧
    (∀ a, ∃ D : V →L[ℝ] ℝ,
      HasFDerivAt (extBeta (tensorOf M) G (b 0) (axis b a)) D (b 3) ∧
      ∀ W, G W (b 0) = 0 → G W (b 3) = 0 → D W =
        rowBeta (fun a => G W (axis b a)) (Bel.Null.rho b (tensorOf M))
          (Bel.Null.sigma b (tensorOf M) L o) (Bel.Null.alpha b (tensorOf M)) a) := by
  have hf := frame_pair hG hb
  constructor
  · intro a c
    obtain ⟨D,hD,hD'⟩ := hasFDerivAt_alpha M (hf a).1 (hf c).1 (hf a).2 (hf c).2
    refine ⟨D,hD,fun W hT hN => (hD' W).trans ?_⟩
    have h := slotsAlpha_eq hw hb ho (fun a => G W (axis b a)) a c
    rw [← vector_eq hG hb hT hN] at h
    rw [← h,hs _ W,hs _ W]
    rfl
  · intro a
    obtain ⟨D,hD,hD'⟩ := hasFDerivAt_beta M (hf a).1 (hf a).2
    refine ⟨D,hD,fun W hT hN => (hD' W).trans ?_⟩
    have h := slotsBeta_eq hw hb ho (fun a => G W (axis b a)) a
    rw [← vector_eq hG hb hT hN] at h
    rw [← h,hs _ W]
    rfl

section Family

variable {A Q S : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace Q]
    {J : ModelWithCorners ℝ A Q} [TopologicalSpace S] [ChartedSpace Q S]

/-- The variation in a fixed vector space with a Weyl form. -/
theorem family (M : V [×4]→L[ℝ] ℝ) (hw : Bel.IsWeyl L (tensorOf M))
    (hG : L.toLinearMap = G.toBilinForm) (hs : ∀ X Y, G X Y = G Y X) {N : S → V} {s : S}
    (hN : MDifferentiableAt J 𝓘(ℝ,V) N s) (hT : ∀ η, G (N η) (b 0) = 0)
    (hu : ∀ η, G (N η) (N η) = 1) (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (h3 : b 3 = N s) (ho : b.orientation = o) (ϑ : TangentSpace J s) :
    let F := tensorOf M
    let W : V := mfderiv J 𝓘(ℝ,V) N s ϑ
    let w : Vector := fun a => G W (axis b a)
    let dα : Square := .of fun a c => mfderiv J 𝓘(ℝ,ℝ)
      (fun η => extAlpha F G (b 0) (axis b a) (axis b c) (N η)) s ϑ
    let dβ : Vector := fun a => mfderiv J 𝓘(ℝ,ℝ)
      (fun η => extBeta F G (b 0) (axis b a) (N η)) s ϑ
    W = w 0 • axis b 0 + w 1 • axis b 1 ∧
    (∀ a c, dα a c = 2 * (w a * Bel.Null.beta b F c + w c * Bel.Null.beta b F a -
      ScreenAlgebra.delta a c * ∑ j, w j * Bel.Null.beta b F j)) ∧
    (∀ a, dβ a = (1/2) * (3 * Bel.Null.rho b F * w a + 3 * Bel.Null.sigma b F L o *
      ∑ j, ScreenAlgebra.epsilon L o b a j * w j - ∑ j, Bel.Null.alpha b F a j * w j)) ∧
    √(squareSq dα) = 2 * √2 * √(vectorSq w) * √(vectorSq (Bel.Null.beta b F)) ∧
    √(vectorSq dβ) ≤ 3/2 * √(vectorSq w) * (|Bel.Null.rho b F| +
      |Bel.Null.sigma b F L o| + √(squareSq (Bel.Null.alpha b F))) := by
  intro F W w dα dβ
  have hN' : HasMFDerivAt J 𝓘(ℝ,V) N s (mfderiv J 𝓘(ℝ,V) N s) := hN.hasMFDerivAt
  have hc (φ : V → ℝ) (D : V →L[ℝ] ℝ) (h : HasFDerivAt φ D (N s)) :
      mfderiv J 𝓘(ℝ,ℝ) (fun η => φ (N η)) s ϑ = D W :=
    congrArg (fun A : TangentSpace J s →L[ℝ] ℝ => A ϑ) (h.hasMFDerivAt.comp s hN').mfderiv
  have hd (φ : V → ℝ) (D : V →L[ℝ] ℝ) (h : HasFDerivAt φ D (N s)) (c : ℝ)
      (h' : ∀ η, φ (N η) = c) : D W = 0 := by
    rw [← hc φ D h,show (fun η => φ (N η)) = fun _ => c from funext h',mfderiv_const]
    rfl
  have hWT : G W (b 0) = 0 := hd (G.flip (b 0)) (G.flip (b 0)) (G.flip (b 0)).hasFDerivAt 0 hT
  have hWN : G W (b 3) = 0 := by
    have h := hd _ _ (G.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) (N s))) 1 hu
    have h2 : G (N s) W + G W (N s) = 0 := h
    rw [hs (N s) W] at h2
    rw [h3]
    linarith
  have hr := rows M hw hG hs hb ho
  have hα (a c : Index) : dα a c = rowAlpha w (Bel.Null.beta b F) a c := by
    obtain ⟨D,hD,hD'⟩ := hr.1 a c
    rw [h3] at hD
    exact (hc _ D hD).trans (hD' W hWT hWN)
  have hβ (a : Index) : dβ a = rowBeta w (Bel.Null.rho b F) (Bel.Null.sigma b F L o)
      (Bel.Null.alpha b F) a := by
    obtain ⟨D,hD,hD'⟩ := hr.2 a
    rw [h3] at hD
    exact (hc _ D hD).trans (hD' W hWT hWN)
  refine ⟨vector_eq hG hb hWT hWN,hα,fun a => ?_,?_,?_⟩
  · simp only [ScreenAlgebra.epsilon_eq hb ho]
    exact hβ a
  · rw [show dα = .of (rowAlpha w (Bel.Null.beta b F)) from Matrix.ext hα]
    exact rowAlpha_length _ _
  · rw [show dβ = _ from funext hβ]
    exact rowBeta_length _ _ _ _

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] {g : BilinearField 𝓘(ℝ,E) M}
    (hg : IsLorentzian 𝓘(ℝ,E) g) {p : M}

local notation "I" => 𝓘(ℝ,E)

/-- Projected angular curvature variation. The normal is a differentiable family with
values in the unit vectors of `T^⊥`, parametrized by the sphere or any other manifold.
Derivatives are taken at a fixed spacetime point, of the extended components with fixed
arguments. The frame is `T,e₁,e₂,N(s)` with `vol(T,N,e₁,e₂)=1`. -/
theorem angular (hv : hg.ricciJet 0 p = 0) {N : S → E} {s : S}
    (hN : MDifferentiableAt J 𝓘(ℝ,E) N s) {b : Basis Slot ℝ (TangentSpace I p)}
    {o : Orientation ℝ (TangentSpace I p) Slot}
    (hT : ∀ η, (g p : Form E) (N η) (b 0) = 0) (hu : ∀ η, (g p : Form E) (N η) (N η) = 1)
    (hb : Observer.LorentzFrame (g p).toBilinForm b 0) (h3 : b 3 = N s)
    (ho : volume (hg.flat p) o ![b 0,b 3,axis b 0,axis b 1] = 1) (ϑ : TangentSpace J s) :
    letI := tangent_finite I p
    let F := hg.curvatureTensor p
    let W : E := mfderiv J 𝓘(ℝ,E) N s ϑ
    let w : Vector := fun a => (g p : Form E) W (axis b a)
    let dα : Square := .of fun a c => mfderiv J 𝓘(ℝ,ℝ)
      (fun η => extAlpha (V := E) F (g p) (b 0) (axis b a) (axis b c) (N η)) s ϑ
    let dβ : Vector := fun a => mfderiv J 𝓘(ℝ,ℝ)
      (fun η => extBeta (V := E) F (g p) (b 0) (axis b a) (N η)) s ϑ
    W = w 0 • axis b 0 + w 1 • axis b 1 ∧
    (∀ a c, dα a c = 2 * (w a * Bel.Null.beta b F c + w c * Bel.Null.beta b F a -
      ScreenAlgebra.delta a c * ∑ j, w j * Bel.Null.beta b F j)) ∧
    (∀ a, dβ a = (1/2) * (3 * Bel.Null.rho b F * w a + 3 * Bel.Null.sigma b F (hg.flat p) o *
      ∑ j, ScreenAlgebra.epsilon (hg.flat p) o b a j * w j - ∑ j, Bel.Null.alpha b F a j * w j)) ∧
    √(squareSq dα) = 2 * √2 * √(vectorSq w) * √(vectorSq (Bel.Null.beta b F)) ∧
    √(vectorSq dβ) ≤ 3/2 * √(vectorSq w) * (|Bel.Null.rho b F| +
      |Bel.Null.sigma b F (hg.flat p) o| + √(squareSq (Bel.Null.alpha b F))) := by
  letI := tangent_finite I p
  exact family (V := E) (G := g p) (L := hg.flat p) (hg.jet 0 p) (ScreenAlgebra.weyl_at hg hb hv)
    rfl (hg.symm p) hN hT hu hb h3 (ScreenAlgebra.orientation (L := hg.flat p) hb ho) ϑ

end Family
end Curvature.Optical.AngularGeometry.NullCurvature
