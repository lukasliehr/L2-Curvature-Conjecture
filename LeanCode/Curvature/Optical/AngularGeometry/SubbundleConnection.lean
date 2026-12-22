import Curvature.Optical.AngularGeometry.BundleProjection

/-!
# The projected connection on a smooth subbundle

`st:fm114-1:metric-projection`. For a compatible connection `D` and a smooth subbundle `S` with
nondegenerate induced metric, `D^S_X Y = π_S D_X Y` is a metric connection on `S`. The rule extends
to every tensor power of `S` and its dual by the evaluation rule.
-/

open Module Finset Function Filter Bundle
open scoped Matrix Topology Manifold ContDiff
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Tensor

variable {A H M : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace H]
    {I : ModelWithCorners ℝ A H} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
    [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

open scoped Matrix.Norms.Elementwise in
/-- The entries of the inverse matrix are smooth functions of the entries. -/
theorem inverse_entry_smooth {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) {m : ι × ι → ℝ}
    (hm : (Matrix.of fun a b => m (a,b)).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun m : ι × ι → ℝ => (Matrix.of fun a b => m (a,b))⁻¹ i j) m := by
  let e : (ι × ι → ℝ) →L[ℝ] Matrix ι ι ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun m => Matrix.of fun i j => m (i,j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let p : Matrix ι ι ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun m => m i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi := (matrix_inverse ι).2.1.contDiffAt ((matrix_inverse ι).1.mem_nhds hm)
  exact p.contDiff.contDiffAt.comp m (ContDiffAt.comp (g := fun A : Matrix ι ι ℝ => A⁻¹) (f := e) m
    hi e.contDiff.contDiffAt)

theorem exists_linear {U W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    (f : U → W) (h : ∀ X Y (c : ℝ), f (c • X + Y) = c • f X + f Y) :
    ∃ L : U →ₗ[ℝ] W, ∀ X, L X = f X := by
  have h₀ : f 0 = 0 := by simpa using h 0 0 1
  exact ⟨⟨⟨f,fun X Y => by simpa using h X Y 1⟩,fun c X => by simpa [h₀] using h X 0 c⟩,
    fun _ => rfl⟩

/-- Linearity of the tensor with components given by the connection formula. -/
theorem components_covar {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module ℝ W]
    {r s : ℕ} (b : Basis ι ℝ W) (c : ℝ) (Γ Δ : Matrix ι ι ℝ) (K D E : Entries ι r s) :
    (components b r s).symm (fun q => covar (c • Γ + Δ) K (c • D + E) q.1 q.2) =
      c • (components b r s).symm (fun q => covar Γ K D q.1 q.2) +
        (components b r s).symm (fun q => covar Δ K E q.1 q.2) := by
  rw [← map_smul,← map_add,covar_linear]
  rfl

namespace Subbundle

variable {G : FibreMetric I F V} {S : Subbundle I F V} (hS : G.Nondegenerate S)

/-- The fibrewise orthogonal projection `π_S`. -/
def projection (x : M) : V x →ₗ[ℝ] S.fibre x := orthogonalProjection (hS x)

/-- The projection fixes `S`, has orthogonal remainder and is determined by these properties. -/
theorem projection_spec (x : M) : (∀ u : S.fibre x, projection hS x u = u) ∧
    (∀ (z : V x) (w : S.fibre x), G.form x (z - projection hS x z) w = 0) ∧
      ∀ (z : V x) (p : S.fibre x), (∀ w : S.fibre x, G.form x (z - p) w = 0) →
        p = projection hS x z :=
  ⟨orthogonalProjection_fix (hS x),orthogonalProjection_normal (hS x),
    fun _ _ => orthogonalProjection_unique (hS x)⟩

/-- The projection preserves the class of smoothness of a section. -/
theorem projection_smooth {n : ℕ∞ω} (hn : n ≤ ∞) {Y : ∀ x, V x} {x : M}
    (hY : ContMDiffAt I (I.prod 𝓘(ℝ,F)) n (fun y => TotalSpace.mk' F y (Y y)) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ,F)) n
      (fun y => TotalSpace.mk' F y (projection hS y (Y y) : V y)) x := by
  obtain ⟨k,s,hs,hb⟩ := S.frame x
  let g (y : M) : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => G.bilinear y (s i y) (s j y)
  have hf {y : M} (h : LinearIndependent ℝ (fun i => s i y) ∧
      Submodule.span ℝ (Set.range fun i => s i y) = S.fibre y) :=
    orthogonalProjection_frame (hS y) (G.symm y) h.1 h.2 (Y y)
  have hg : ContMDiffAt I 𝓘(ℝ,Fin k × Fin k → ℝ) n
      (fun y (q : Fin k × Fin k) => g y q.1 q.2) x :=
    contMDiffAt_pi_space.mpr fun q => G.smooth_pair hn ((hs q.1).of_le hn) ((hs q.2).of_le hn)
  have hi (i j : Fin k) : ContMDiffAt I 𝓘(ℝ,ℝ) n (fun y => (g y)⁻¹ i j) x :=
    ((inverse_entry_smooth i j (m := fun q => g x q.1 q.2)
      (hf hb.self_of_nhds).1).of_le hn).contMDiffAt.comp x hg
  have hc (i : Fin k) : ContMDiffAt I 𝓘(ℝ,ℝ) n
      (fun y => ∑ j, (g y)⁻¹ i j * G.form y (Y y) (s j y)) x :=
    ContMDiffAt.sum fun j _ => (hi i j).smul (G.smooth_pair hn hY ((hs j).of_le hn))
  refine (ContMDiffAt.sum_section (s := univ) fun i _ => (hc i).smul_section
    ((hs i).of_le hn)).congr_of_eventuallyEq (hb.mono fun y hy => ?_)
  change TotalSpace.mk' F y _ = TotalSpace.mk' F y _
  exact congrArg _ (hf hy).2

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    (D : CovariantDerivative I F V)

/-- The projected connection, `D^S_X Y = π_S D_X Y` for sections `Y` of `S`. -/
def connection (Y : ∀ y, S.fibre y) (x : M) : TangentSpace I x →ₗ[ℝ] S.fibre x :=
  projection hS x ∘ₗ (D (fun y => (Y y : V y)) x).toLinearMap

/-- A section of `S` is differentiable at x. -/
def Differentiable (Y : ∀ y, S.fibre y) (x : M) : Prop :=
  MDifferentiableAt I (I.prod 𝓘(ℝ,F)) (fun y => TotalSpace.mk' F y (Y y : V y)) x

variable {D} (hD : G.Compatible D)

/-- The projected connection in one direction as a metric rule on sections of `S`. -/
def rule {x : M} (v : TangentSpace I x) :
    MetricRule (Direction.tangent I v) (fun y => S.fibre y) :=
  (G.rule hD v).project S.fibre hS (by
    obtain ⟨k,s,hs,hb⟩ := S.frame x
    exact ⟨k,s,fun i => D (s i) x v,fun i => ⟨(hs i).mdifferentiableAt (by simp),rfl⟩,hb⟩)

theorem rule_has {x : M} (v : TangentSpace I x) (Y : ∀ y, S.fibre y) (a : S.fibre x) :
    (rule hS hD v).has Y a ↔ Differentiable Y x ∧ connection hS D Y x v = a := by
  constructor
  · rintro ⟨Y',h,rfl⟩
    exact ⟨h.1,by rw [← h.2]; rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨_,⟨h,rfl⟩,rfl⟩

include hD in
/-- The projected connection is a metric connection. It is linear in the direction by its type,
additive, obeys the Leibniz rule and the product rule for the induced metric. -/
theorem connection_metric {x : M} {Y Z : ∀ y, S.fibre y} (hY : Differentiable Y x)
    (hZ : Differentiable Z x) (X : TangentSpace I x) :
    connection hS D (Y + Z) x X = connection hS D Y x X + connection hS D Z x X ∧
    (∀ f : M → ℝ, MDifferentiableAt I 𝓘(ℝ,ℝ) f x → connection hS D (f • Y) x X =
      mvfderiv I f x X • Y x + f x • connection hS D Y x X) ∧
    mvfderiv I (fun y => G.form y (Y y) (Z y)) x X =
      G.form x (connection hS D Y x X) (Z x) + G.form x (Y x) (connection hS D Z x X) := by
  refine ⟨?_,fun f hf => ?_,?_⟩
  · have h := D.isCovariantDerivativeOnUniv.add hY hZ trivial
    refine (congrArg (projection hS x) (DFunLike.congr_fun h X)).trans ?_
    rw [add_apply,map_add]
    rfl
  · have h := D.isCovariantDerivativeOnUniv.leibniz hY hf trivial
    refine (congrArg (projection hS x) (DFunLike.congr_fun h X)).trans ?_
    rw [add_apply,map_add,ContinuousLinearMap.smulRight_apply,smul_apply,map_smul,map_smul,
      (projection_spec hS x).1,add_comm]
    rfl
  · exact ((rule hS hD X).metric ((rule_has hS hD X Y _).mpr ⟨hY,rfl⟩)
      ((rule_has hS hD X Z _).mpr ⟨hZ,rfl⟩)).2

/-- A smooth connection projects to a smooth connection. -/
theorem connection_smooth [IsManifold I 1 M] [CovariantDerivative.ContMDiffCovariantDerivative D ∞]
    {Y : ∀ y, S.fibre y}
    (hY : ContMDiff I (I.prod 𝓘(ℝ,F)) ∞ (fun y => TotalSpace.mk' F y (Y y : V y)))
    {X : ∀ y, TangentSpace I y}
    (hX : ContMDiff I I.tangent ∞ (fun y => (⟨y,X y⟩ : TangentBundle I M))) :
    ContMDiff I (I.prod 𝓘(ℝ,F)) ∞
      (fun y => TotalSpace.mk' F y (connection hS D Y y (X y) : V y)) := by
  intro x
  have h := (CovariantDerivative.ContMDiffCovariantDerivative.contMDiff
    (cov := D) (k := ∞)).contMDiff
    (σ := fun y => (Y y : V y)) (contMDiffOn_univ.mpr hY)
  exact projection_smooth hS le_rfl
    (ContMDiffAt.clm_bundle_apply ((contMDiffOn_univ.mp h) x) (hX x))

/-! ### Tensor powers -/

variable {r s : ℕ}

/-- `F'` is the derivative `D^S_X F` of the tensor section `F` of type `(r,s)` over `S`, by the
evaluation rule and the dual rule. -/
def TensorDerivative {x : M} (X : TangentSpace I x) (F : ∀ y, Tensor (S.fibre y) r s)
    (F' : Tensor (S.fibre x) r s) : Prop := (rule hS hD X).HasTensor F F'

/-- The induced inner product of mixed tensors over `S`. -/
def tensorPair (y : M) (F G' : Tensor (S.fibre y) r s) : ℝ :=
  metricPair (inducedFlat (hS y)) r s F G'

/-- The connection on tensor powers of `S` and its dual is metric. -/
theorem tensor_metric {x : M} (X : TangentSpace I x) {F K : ∀ y, Tensor (S.fibre y) r s}
    {F' K' : Tensor (S.fibre x) r s} (hF : TensorDerivative hS hD X F F')
    (hK : TensorDerivative hS hD X K K') :
    MDifferentiableAt I 𝓘(ℝ,ℝ) (fun y => tensorPair hS y (F y) (K y)) x ∧
      mvfderiv I (fun y => tensorPair hS y (F y) (K y)) x X =
        tensorPair hS x F' (K x) + tensorPair hS x (F x) K' := MetricRule.HasTensor.metric hF hK

/-- A tensor section with differentiable values on a smooth frame and on its dual frame has a
derivative in every direction. The derivative is unique and linear in the direction. -/
theorem tensor_connection {x : M} {F : ∀ y, Tensor (S.fibre y) r s} {k : ℕ}
    {s' : Fin k → ∀ y, S.fibre y} (hs : ∀ i, Differentiable (s' i) x)
    (hb : ∀ᶠ y in 𝓝 x, LinearIndependent ℝ (fun i => s' i y) ∧
      ⊤ ≤ Submodule.span ℝ (Set.range fun i => s' i y))
    (hF : ∀ (I' : Fin r → Fin k) (J' : Fin s → Fin k), MDifferentiableAt I 𝓘(ℝ,ℝ) (fun y =>
      evaluate (fun a => ∑ j,
        (Matrix.of fun i j => inducedFlat (hS y) (s' i y) (s' j y))⁻¹ (I' a) j •
        inducedFlat (hS y) (s' j y)) (fun b => s' (J' b) y) (F y)) x) :
    ∃! L : TangentSpace I x →ₗ[ℝ] Tensor (S.fibre x) r s,
      ∀ X, TensorDerivative hS hD X F (L X) := by
  let e (X : TangentSpace I x) : (rule hS hD X).Frame (Fin k) :=
    ⟨s',fun i => connection hS D (s' i) x X,fun i => (rule_has hS hD X _ _).mpr ⟨hs i,rfl⟩,hb⟩
  let D' (X : TangentSpace I x) : Tensor.Entries (Fin k) r s :=
    Matrix.of fun I' J' => mvfderiv I (fun y => (e 0).array F y I' J') x X
  have hd (X : TangentSpace I x) : TensorDerivative hS hD X F ((e X).tensor F (D' X)) :=
    (e X).hasTensor fun I' J' => ⟨hF I' J',rfl⟩
  have hΓ (X Y : TangentSpace I x) (c : ℝ) : (e (c • X + Y)).Γ = c • (e X).Γ + (e Y).Γ := by
    ext i j
    change (e 0).base.repr (connection hS D (s' j) x (c • X + Y)) i = _
    rw [map_add,map_smul,map_add,map_smul]
    rfl
  have hD' (X Y : TangentSpace I x) (c : ℝ) : D' (c • X + Y) = c • D' X + D' Y := by
    ext I' J'
    change mvfderiv I _ x (c • X + Y) = _
    rw [map_add,map_smul]
    rfl
  have hT (Z : TangentSpace I x) (E : Tensor.Entries (Fin k) r s) : (e Z).tensor F E =
      (components (e 0).base r s).symm fun q => covar (e Z).Γ ((e 0).array F x) E q.1 q.2 := by
    have hz : (e Z).base = (e 0).base := rfl
    have ha : (e Z).array F x = (e 0).array F x := rfl
    rw [MetricRule.Frame.tensor,hz,ha]
  clear_value e D'
  have hl (X Y : TangentSpace I x) (c : ℝ) : (e (c • X + Y)).tensor F (D' (c • X + Y)) =
      c • (e X).tensor F (D' X) + (e Y).tensor F (D' Y) := by
    have h₀ : ((components (e 0).base r s).symm fun q => covar (e (c • X + Y)).Γ
        ((e 0).array F x) (D' (c • X + Y)) q.1 q.2) = (components (e 0).base r s).symm fun q =>
          covar (c • (e X).Γ + (e Y).Γ) ((e 0).array F x) (c • D' X + D' Y) q.1 q.2 :=
      congrArg₂ (fun Γ E => (components (e 0).base r s).symm fun q =>
        covar Γ ((e 0).array F x) E q.1 q.2) (hΓ X Y c) (hD' X Y c)
    have h₁ := components_covar (e 0).base c (e X).Γ (e Y).Γ ((e 0).array F x) (D' X) (D' Y)
    exact (hT _ _).trans (h₀.trans (h₁.trans
      (congrArg₂ (fun a b => c • a + b) (hT X _).symm (hT Y _).symm)))
  obtain ⟨L,hL⟩ := exists_linear (fun X => (e X).tensor F (D' X)) hl
  refine ⟨L,fun X => (hL X).symm ▸ hd X,fun L' hL' => LinearMap.ext fun X => ?_⟩
  exact ((hL' X).unique (hd X)).trans (hL X).symm

end Subbundle
end Curvature.Optical.AngularGeometry
