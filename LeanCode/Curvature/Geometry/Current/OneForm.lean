import Curvature.Geometry.Current.Estimate

/-!
# The current as a frame-independent one-form

For fixed test vector each of the two terms is a trace in an orthonormal
basis. This identifies the scalar formula in a local normal frame with
the corresponding geometric covector.
-/

open Filter Module Set IsManifold Bundle FiberBundle
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

namespace Curvature.Current

open Observer

variable {ι κ T V W : Type*} [Fintype ι] [Fintype κ]
    [AddCommGroup T] [Module ℝ T] [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Diagonal trace of a bilinear form in any orthonormal basis. -/
theorem sum_diagonal [DecidableEq ι] [DecidableEq κ]
    {g : LinearMap.BilinForm ℝ T} {b : Basis ι ℝ T} {c : Basis κ ℝ T}
    (hb : OrthoFrame g b) (hc : OrthoFrame g c) (L : LinearMap.BilinForm ℝ T) :
    ∑ i, L (b i) (b i) = ∑ j, L (c j) (c j) := by
  have H (i j : ι) : ∑ k, b.repr (c k) i * b.repr (c k) j = if i = j then 1 else 0 := by
    have hg : LinearMap.BilinForm.toMatrix b g = 1 := by
      ext i j
      rw [LinearMap.BilinForm.toMatrix_apply, hb, Matrix.one_apply]
    have h := hc.inverse_gram b
    rw [hg, inv_one] at h
    simpa [Matrix.one_apply] using congrArg (fun A : Matrix ι ι ℝ => A i j) h.symm
  have hL (u : T) : L u u = ∑ i, ∑ j, b.repr u i * b.repr u j * L (b i) (b j) := by
    calc
      _ = L.flip u (∑ i, b.repr u i • b i) := by rw [b.sum_repr]; rfl
      _ = _ := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul]
        change b.repr u i * L (b i) u = _
        conv_lhs => arg 2; rw [← b.sum_repr u]
        simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]
  conv_rhs =>
    enter [2, k]
    rw [hL]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, H]
  simp

/-- The current with a moving identification `J`, a fibre map `F`, and its
induced covariant differential `L`. -/
def oneForm (b : Basis ι ℝ T) (J : T →ₗ[ℝ] V) (F : V →ₗ[ℝ] W)
    (L : T →ₗ[ℝ] V →ₗ[ℝ] W) : Dual ℝ T where
  toFun x := ∑ j, (⟪F (J (b j)), L (b j) (J x)⟫ - ⟪F (J x), L (b j) (J (b j))⟫)
  map_add' x y := by
    simp only [map_add, inner_add_left, inner_add_right, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    ring
  map_smul' r x := by
    simp only [map_smul, inner_smul_left, inner_smul_right, RingHom.id_apply, smul_eq_mul,
      Finset.mul_sum, mul_sub]
    simp

theorem oneForm_apply (b : Basis ι ℝ T) (J : T →ₗ[ℝ] V) (F : V →ₗ[ℝ] W)
    (L : T →ₗ[ℝ] V →ₗ[ℝ] W) (x : T) :
    oneForm b J F L x = (∑ j, ⟪F (J (b j)), L (b j) (J x)⟫) -
      ⟪F (J x), ∑ j, L (b j) (J (b j))⟫ := by
  simp only [oneForm, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, Finset.sum_sub_distrib]

theorem oneForm_independent [DecidableEq ι] [DecidableEq κ]
    {g : LinearMap.BilinForm ℝ T} {b : Basis ι ℝ T} {c : Basis κ ℝ T}
    (hb : OrthoFrame g b) (hc : OrthoFrame g c)
    (J : T →ₗ[ℝ] V) (F : V →ₗ[ℝ] W) (L : T →ₗ[ℝ] V →ₗ[ℝ] W) :
    oneForm b J F L = oneForm c J F L := by
  ext x
  let A : LinearMap.BilinForm ℝ T := LinearMap.mk₂ ℝ
    (fun u v => ⟪F (J u), L v (J x)⟫ - ⟪F (J x), L u (J v)⟫)
    (by intros; simp [inner_add_left, inner_add_right]; ring)
    (by intros; simp [inner_smul_left, inner_smul_right, mul_sub])
    (by intros; simp [inner_add_right]; ring)
    (by intros; simp [inner_smul_right, mul_sub])
  exact sum_diagonal hb hc A

section Bundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {V W : M → Type*} [TopologicalSpace (TotalSpace A V)] [TopologicalSpace (TotalSpace B W)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
    [FiberBundle A V] [FiberBundle B W] [VectorBundle ℝ A V] [VectorBundle ℝ B W]
    [ContMDiffVectorBundle 1 A V I] [FiniteDimensional ℝ A]
    {p : M} {D : CovariantDerivative I A V} {D' : CovariantDerivative I B W}
    {F : ∀ q, V q →L[ℝ] W q}

/-- Both slots of the induced covariant derivative are linear on the actual fibres. -/
def homDifferential (D : CovariantDerivative I A V) (D' : CovariantDerivative I B W)
    (F : ∀ q, V q →L[ℝ] W q)
    (hF : MDifferentiableAt I (I.prod 𝓘(ℝ, A →L[ℝ] B))
      (fun q => TotalSpace.mk' (A →L[ℝ] B) q (F q)) p) :
    TangentSpace I p →ₗ[ℝ] V p →ₗ[ℝ] W p where
  toFun u := homMap D D' F hF (extend E u)
  map_add' u v := by
    ext w
    change diffHom D D' F (extend E (u + v)) (extend A w) p =
      diffHom D D' F (extend E u) (extend A w) p + diffHom D D' F (extend E v) (extend A w) p
    simp only [diffHom, Pi.sub_apply, imageSection, along, extend_apply_self, map_add]
    abel
  map_smul' r u := by
    ext w
    change diffHom D D' F (extend E (r • u)) (extend A w) p =
      r • diffHom D D' F (extend E u) (extend A w) p
    simp only [diffHom, Pi.sub_apply, imageSection, along, extend_apply_self, map_smul, smul_sub]

theorem homDifferential_apply
    (hF : MDifferentiableAt I (I.prod 𝓘(ℝ, A →L[ℝ] B))
      (fun q => TotalSpace.mk' (A →L[ℝ] B) q (F q)) p)
    (X : ∀ q : M, TangentSpace I q) {s : ∀ q, V q}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, A)) (T% s) p) :
    homDifferential D D' F hF (X p) (s p) = diffHom D D' F X s p := by
  change homMap D D' F hF (extend E (X p)) (s p) = _
  rw [homMap_apply _ _ hs]
  simp only [diffHom, Pi.sub_apply, imageSection, along, extend_apply_self]

variable [FiniteDimensional ℝ E] {g : BilinearField I M}
    {J : ∀ q : M, TangentSpace I q ≃L[ℝ] V q}

/-- The current in the proposition, evaluated by any orthonormal basis. -/
def current (hg : IsRiemannian I g) (D : CovariantDerivative I A V)
    (D' : CovariantDerivative I B W) (F : ∀ q, V q →L[ℝ] W q)
    (hF : MDifferentiable I (I.prod 𝓘(ℝ, A →L[ℝ] B))
      (fun q => TotalSpace.mk' (A →L[ℝ] B) q (F q)))
    (J : ∀ q : M, TangentSpace I q ≃L[ℝ] V q) (p : M) : Dual ℝ (TangentSpace I p) :=
  oneForm (hg.exists_ortho p).choose (J p).toLinearEquiv.toLinearMap (F p).toLinearMap
    (homDifferential D D' F (hF p))

theorem current_basis [DecidableEq ι] (hg : IsRiemannian I g)
    (hF : MDifferentiable I (I.prod 𝓘(ℝ, A →L[ℝ] B))
      (fun q => TotalSpace.mk' (A →L[ℝ] B) q (F q)))
    {b : Basis ι ℝ (TangentSpace I p)} (hb : OrthoFrame (g p).toBilinForm b) :
    current hg D D' F hF J p =
      oneForm b (J p).toLinearEquiv.toLinearMap (F p).toLinearMap (homDifferential D D' F (hF p)) :=
  oneForm_independent (hg.exists_ortho p).choose_spec hb _ _ _

/-- Raise the current using the Riemannian metric. -/
def sharp (hg : IsRiemannian I g) (D : CovariantDerivative I A V)
    (D' : CovariantDerivative I B W) (F : ∀ q, V q →L[ℝ] W q)
    (hF : MDifferentiable I (I.prod 𝓘(ℝ, A →L[ℝ] B))
      (fun q => TotalSpace.mk' (A →L[ℝ] B) q (F q)))
    (J : ∀ q : M, TangentSpace I q ≃L[ℝ] V q) (p : M) : TangentSpace I p :=
  (hg.flat p).symm (current hg D D' F hF J p)

theorem sharp_eq_raised [DecidableEq ι] (hg : IsRiemannian I g)
    (hF : MDifferentiable I (I.prod 𝓘(ℝ, A →L[ℝ] B))
      (fun q => TotalSpace.mk' (A →L[ℝ] B) q (F q)))
    {b : Basis ι ℝ (TangentSpace I p)} (hb : OrthoFrame (g p).toBilinForm b)
    {X : ι → ∀ q : M, TangentSpace I q} (hX : ∀ i, X i p = b i)
    {u : ι → ∀ q, V q} (hu : ∀ i, MDifferentiableAt I (I.prod 𝓘(ℝ, A)) (T% (u i)) p)
    (hj : ∀ i, u i p = J p (X i p)) :
    sharp hg D D' F hF J p = raised D D' F X u p := by
  apply (hg.flat p).injective
  apply b.ext
  intro i
  rw [sharp, LinearEquiv.apply_symm_apply, current_basis hg hF hb, hg.flat_apply]
  have hcomp : g p (raised D D' F X u p) (b i) = currentComponent D D' F X u i p := by
    change (g p).toBilinForm _ _ = _
    rw [hb.coord, raised]
    simp [map_sum, hX, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [hcomp]
  change (∑ j, (⟪F p (J p (b j)), homDifferential D D' F (hF p) (b j) (J p (b i))⟫ -
    ⟪F p (J p (b i)), homDifferential D D' F (hF p) (b j) (J p (b j))⟫)) = _
  unfold currentComponent component
  apply Finset.sum_congr rfl
  intro j _
  rw [← hX i, ← hX j, ← hj i, ← hj j, homDifferential_apply _ _ (hu i),
    homDifferential_apply _ _ (hu j)]
  rfl

end Bundle

end Curvature.Current
