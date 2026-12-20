import Curvature.Geometry.Current.Tangent

/-!
# Bundle curvature as a tensor on the actual fibres

Antisymmetrize the covariant Hessian applied to each fixed fibre input.
The resulting map agrees with the connection curvature evaluated in any
normal frame. The construction permits a zero-dimensional fibre.
-/

open Filter Module Set IsManifold Bundle FiberBundle
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Current

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ E] {g : BilinearField I M}
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {V : M → Type*} [TopologicalSpace (TotalSpace A V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle A V] [VectorBundle ℝ A V] [ContMDiffVectorBundle ∞ A V I]
    [FiniteDimensional ℝ A] {p : M} {U : Set M}
    {D : CovariantDerivative I A V}
    {X Y : ∀ q : M, TangentSpace I q}

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] in
private theorem smooth_extension (v : V p) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ContMDiffOn I (I.prod 𝓘(ℝ, A)) ∞ (T% (extend A v)) U := by
  obtain ⟨W, hw, he⟩ := exists_contMDiffOn_extend (k := ∞) I A v
  obtain ⟨U, hU, ho, hp⟩ := mem_nhds_iff.mp hw
  exact ⟨U, ho, hp, he.mono hU⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] in
private theorem mdiff_extension (hd : SmoothConnection D) (v : V p) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] A))
      (fun q => TotalSpace.mk' (E →L[ℝ] A) q (D (extend A v) q)) p := by
  obtain ⟨U, ho, hp, hs⟩ := smooth_extension (I := I) (A := A) v
  have H := (hd U ho).contMDiff (σ := extend A v) (by simpa using hs)
  exact (H.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)

def directions (hg : SmoothMetric I g) (hd : SmoothConnection D) (v : V p) :
    TangentSpace I p →ₗ[ℝ] TangentSpace I p →ₗ[ℝ] V p :=
  let H := baseDifferential hg D (D (extend A v)) (mdiff_extension hd v)
  H - H.flip

theorem directions_normal (hg : SmoothMetric I g) (hd : SmoothConnection D)
    (ho : IsOpen U) (hp : p ∈ U)
    (hX : ContMDiffOn I I.tangent ∞ (T% X) U)
    (hY : ContMDiffOn I I.tangent ∞ (T% Y) U)
    (hx : hg.vectorDerivative X p = 0) (hy : hg.vectorDerivative Y p = 0) (v : V p) :
    directions hg hd v (X p) (Y p) = curvatureMap D X Y p v := by
  obtain ⟨W, hw, hpw, hs⟩ := smooth_extension (I := I) (A := A) v
  have H := curvatureMap_apply hg hd (ho.inter hw) ⟨hp, hpw⟩
    (hX.mono inter_subset_left) (hY.mono inter_subset_left) hx hy (hs.mono inter_subset_right)
  rw [extend_apply_self] at H
  have h₁ := baseDifferential_apply hg D (mdiff_extension hd v) (X p)
    ((hY.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
  have h₂ := baseDifferential_apply hg D (mdiff_extension hd v) (Y p)
    ((hX.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
  rw [hy, zero_apply, map_zero, sub_zero] at h₁
  rw [hx, zero_apply, map_zero, sub_zero] at h₂
  unfold directions
  dsimp only
  rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.flip_apply, h₁, h₂, H]
  rfl

/-- Linear extension in the acted-on fibre input, for a basis of any rank. -/
def extendDirections {ι T R : Type*} [Fintype ι] [AddCommGroup T] [Module ℝ T]
    [AddCommGroup R] [Module ℝ R] (b : Basis ι ℝ R) (C : R → T →ₗ[ℝ] T →ₗ[ℝ] R) :
    T →ₗ[ℝ] T →ₗ[ℝ] R →ₗ[ℝ] R :=
  LinearMap.mk₂ ℝ (fun u v => b.constr ℝ (fun i => C (b i) u v))
    (by intro x y z; rw [← map_add]; congr 1; funext i; rw [map_add]; rfl)
    (by intro r x y; rw [← map_smul]; congr 1; funext i; rw [map_smul]; rfl)
    (by intro x y z; rw [← map_add]; congr 1; funext i; exact map_add _ _ _)
    (by intro r x y; rw [← map_smul]; congr 1; funext i; exact map_smul _ _ _)

/-- The three input slots are linear, with the two base directions first. -/
def bundleCurvature (hg : SmoothMetric I g) (hd : SmoothConnection D) (p : M) :
    TangentSpace I p →ₗ[ℝ] TangentSpace I p →ₗ[ℝ] V p →ₗ[ℝ] V p :=
  letI := VectorBundle.finiteDimensional ℝ A V p
  extendDirections (finBasis ℝ (V p)) (directions hg hd)

theorem bundleCurvature_normal (hg : SmoothMetric I g) (hd : SmoothConnection D)
    (ho : IsOpen U) (hp : p ∈ U)
    (hX : ContMDiffOn I I.tangent ∞ (T% X) U)
    (hY : ContMDiffOn I I.tangent ∞ (T% Y) U)
    (hx : hg.vectorDerivative X p = 0) (hy : hg.vectorDerivative Y p = 0) :
    bundleCurvature hg hd p (X p) (Y p) = curvatureMap D X Y p := by
  letI := VectorBundle.finiteDimensional ℝ A V p
  let b := finBasis ℝ (V p)
  apply b.ext
  intro i
  change b.constr ℝ (fun k => directions hg hd (b k) (X p) (Y p)) (b i) = _
  rw [Basis.constr_basis, directions_normal hg hd ho hp hX hY hx hy]

end Curvature.Current
