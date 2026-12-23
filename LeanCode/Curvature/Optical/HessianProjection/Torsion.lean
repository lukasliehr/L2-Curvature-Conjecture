import Curvature.Optical.AngularGeometry.ScreenNorm
import Curvature.Optical.HessianProjection.Frame
import Curvature.Optical.HessianProjection.Setting
import Curvature.Optical.HessianProjection.Slab
import Curvature.TransportCap.Lengths

/-!
# The torsion covector and the lengths of zero extensions

For Definition `st:fm144-1:geometry-cap-input`. On the normal product the torsion is
`ζ = k₁ + d_P log b` with `k₁ = k(N,·)` on the screen, and Lemma `st:A-exact:frame` gives
`α = k₁^♯ - ζ^♯ = -∇_P log b`. Raising with the slice metric preserves lengths and takes screen
covectors to screen vectors. The length of a screen tensor in two orthonormal screen vectors is the
length of its zero extension in three orthonormal spatial vectors.
-/

open Filter Set Module Manifold IsManifold Function
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Canonical

open AngularGeometry AngularGeometry.NormalSlab PhaseSlab
open Chart (Form Lin)
open Observer (OrthoFrame)

section Raise

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    (D : NormalSlab J E M) (p : ℝ × M)

/-- The vector dual to a covector of the slice. -/
def raise (a : Lin E ℝ) : E := (D.slice p).inverse a

variable {D p} (hp : p.1 ∈ J.carrier)
include hp

theorem raise_pair (a : Lin E ℝ) (Y : E) : D.slice p (raise D p a) Y = a Y :=
  DFunLike.congr_fun ((slice_invertible hp).self_apply_inverse a) Y

theorem raise_unique {a : Lin E ℝ} {X : E} (h : ∀ Y, D.slice p X Y = a Y) : X = raise D p a :=
  (slice_invertible hp).injective <| ContinuousLinearMap.ext fun Y =>
    (h Y).trans (raise_pair hp a Y).symm

/-- Lowering a vector preserves its length. -/
theorem len_lower (X : E) : len D p (one (D.slice p X)) = D.length p X := by
  have hb := sliceBasis_ortho (D := D) hp
  rw [len_frame hp hb,NormalSlab.length]
  congr 1
  refine Eq.trans ?_ (hb.squared X).symm
  refine ((Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp _).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖D.slice p X (sliceBasis D p i)‖ ^ 2 = _
  rw [Real.norm_eq_abs,sq_abs]
  exact congrArg (· ^ 2) (hb.coord X i)

/-- Raising a covector preserves its length. -/
theorem raise_length (a : Lin E ℝ) : D.length p (raise D p a) = len D p (one a) := by
  rw [← len_lower hp,show D.slice p (raise D p a) = a from
    ContinuousLinearMap.ext (raise_pair hp a)]

end Raise

section Screens

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) {p : ℝ × M} {θ : A} {r : ℕ}

variable (p θ) in
/-- `k₁ = k(N,·)` on the screen, with zero extension. -/
def k₁ : Lin E ℝ := (D.k p (PhaseSlab.normal P p θ)).comp (projN P p θ)

/-- The spatial slots of a covariant spacetime tensor. -/
def spatialSlots (F : (ℝ × E) [×r]→L[ℝ] ℝ) : E [×r]→L[ℝ] ℝ :=
  F.compContinuousLinearMap fun _ => .inr ℝ ℝ E

omit [FiniteDimensional ℝ E] in
theorem spatialSlots_one (a : (ℝ × E) →L[ℝ] ℝ) :
    spatialSlots (one a) = one (a.comp (.inr ℝ ℝ E)) := rfl

omit [FiniteDimensional ℝ E] in
theorem spatialSlots_two (B : Form (ℝ × E)) :
    spatialSlots (two B) = two (B.bilinearComp (.inr ℝ ℝ E) (.inr ℝ ℝ E)) := rfl

/-- `ζ = k₁ + d_P log b`. -/
theorem zeta_eq (Y : E) : zeta P p θ Y = k₁ P p θ Y +
    screenD P p θ (fun q => Real.log (P.b q θ)) Y := by
  change (P.jet p θ).kappa (0,Y) + diff J (P.logb θ) p (P.proj p θ (0,Y)) = _
  have h₁ : (P.jet p θ).kappa (0,Y) = k₁ P p θ Y := by
    change (P.jet p θ).k (P.N p θ) (P.proj p θ (0,Y)) = _
    rw [proj_slice]
    rfl
  rw [h₁,proj_slice]
  rfl

/-- A sum over the lists in `Fin (n+1)` whose terms vanish on the lists containing zero is the sum
over the shifted lists in `Fin n`. -/
theorem sum_shift {n : ℕ} {f : (Fin r → Fin n) → ℝ} {g : (Fin r → Fin (n+1)) → ℝ}
    (h₀ : ∀ I i, I i = 0 → g I = 0) (h : ∀ a, f a = g fun i => (a i).succ) :
    ∑ a, f a = ∑ I, g I := by
  refine Finset.sum_of_injOn (fun a i => (a i).succ) (fun a _ b _ hab => funext fun i =>
    Fin.succ_injective _ (congrFun hab i)) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    (fun I _ hI => ?_) fun a _ => h a
  by_contra! hg
  have hc (i : Fin r) : I i ≠ 0 := fun hi => hg (h₀ I i hi)
  exact hI ⟨fun i => (I i).pred (hc i),Finset.mem_coe.mpr (Finset.mem_univ _),
    funext fun i => Fin.succ_pred _ _⟩

/-- A spacetime tensor which vanishes if one argument is the time normal has the length of its
spatial slots. -/
theorem size_slice (hp : p.1 ∈ J.carrier) {F : (ℝ × E) [×r]→L[ℝ] ℝ}
    (hF : ∀ m i, m i = D.T p → F m = 0) : PhaseSlab.size D p F = len D p (spatialSlots F) := by
  have hc := sliceBasis_ortho (D := D) hp
  obtain ⟨b,h₀,h₁,hb⟩ := adapted_frame D hp hc
  refine (sq_eq_sq₀ (size_nonneg D F) (len_nonneg _)).mp ?_
  rw [size_sq D hp hb,len_frame hp hc,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine (sum_shift (fun I i hi => ?_) fun a => ?_).symm
  · rw [hF _ i (by rw [hi,h₀]),norm_zero]
    norm_num
  · change ‖F fun i => ((0:ℝ),sliceBasis D p (a i))‖ ^ 2 = ‖F fun i => b (a i).succ‖ ^ 2
    simp only [h₁]

/-- The length of a real spatial two-tensor is the length of the bilinear form. -/
theorem length_spatial (hp : p.1 ∈ J.carrier) (F : Form (ℝ × E)) :
    TransportCap.tensorLength D p (TransportCap.spatial F) = len D p (spatialSlots (two F)) := by
  have hc := sliceBasis_ortho (D := D) hp
  refine (sq_eq_sq₀ (TransportCap.length_nonneg _) (len_nonneg _)).mp ?_
  rw [TransportCap.spatial_length hp hc,len_frame hp hc,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ← (finTwoArrowEquiv (Fin 3)).symm.sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact ((sq_abs _).symm.trans (congrArg (· ^ 2) (Real.norm_eq_abs _).symm))

variable [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)
include hp hθ

/-- The covectors `ζ` and `k₁` are extended by the projection, and their raised vectors lie in the
screen. -/
theorem raise_screen : k₁ P p θ (PhaseSlab.normal P p θ) = 0 ∧
    (∀ Y, k₁ P p θ (projN P p θ Y) = k₁ P p θ Y) ∧
    projN P p θ (raise D p (zeta P p θ)) = raise D p (zeta P p θ) ∧
    projN P p θ (raise D p (k₁ P p θ)) = raise D p (k₁ P p θ) := by
  have h₀ (a : Lin E ℝ) (ha : ∀ Y, a (projN P p θ Y) = a Y) :
      projN P p θ (raise D p a) = raise D p a :=
    raise_unique hp fun Y => by rw [projN_symm P hp,raise_pair hp,ha]
  have h₁ (Y : E) : k₁ P p θ (projN P p θ Y) = k₁ P p θ Y :=
    congrArg (D.k p (PhaseSlab.normal P p θ)) (projN_zero P hp hθ Y)
  have h₂ : projN P p θ (PhaseSlab.normal P p θ) = 0 := by
    rw [projN_apply,PhaseSlab.normal_unit P hp hθ,one_smul,sub_self]
  refine ⟨?_,h₁,h₀ _ fun Y => (extended P hp hθ Y Y).2.1,h₀ _ h₁⟩
  exact (congrArg (D.k p (PhaseSlab.normal P p θ)) h₂).trans (map_zero _)

/-- The length of a screen tensor is the length of its zero extension to the slice. -/
theorem size_screen {F : (ℝ × E) [×r]→L[ℝ] ℝ} (hF : AngularGeometry.pull (P.proj p θ) F = F) :
    P.size p θ F = len D p (spatialSlots F) := by
  obtain ⟨e,he⟩ := PhaseSlab.exists_frame P hp hθ
  obtain ⟨c,hc,h₀,h₁⟩ := TransportCap.ScreenFrame.slice hp hθ he
  have hl := P.laws hp hθ
  have hs : P.ScreenPair p θ e := ⟨fun a => ⟨(hl.symm _ _).trans (he.mem a).1,
    (hl.symm _ _).trans (he.mem a).2⟩,he.ortho⟩
  rw [hs.size hp hθ,frameLength_eq,len_frame hp hc]
  congr 1
  refine sum_shift (fun I i hi => ?_) fun a => ?_
  · have h₃ : F (fun i => ((0:ℝ),c (I i))) = 0 := by
      rw [← hF,AngularGeometry.pull_apply]
      refine F.map_coord_zero i ?_
      rw [hi,h₀]
      exact hl.proj_N
    change ‖F fun i => ((0:ℝ),c (I i))‖ ^ 2 = 0
    rw [h₃,norm_zero]
    norm_num
  · change F (e ∘ a) ^ 2 = ‖F fun i => ((0:ℝ),c (a i).succ)‖ ^ 2
    rw [Real.norm_eq_abs,sq_abs]
    exact congrArg (fun m => F m ^ 2) (funext fun i => (h₁ (a i)).symm)

end Screens

section Acceleration

open Angular (Space Sphere ChartPlane)
open HessianProjection (jet jet_laws alpha_vectors)
open NormalData (Event)
open NormalizedPhase.Interval

set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {J : Time.Domain} {D : NormalSlab J Space Space}
    (P : PositivePhase D ChartPlane (univ : Set Sphere)) {p : Event} (θ : Sphere)
    (hp : p.1 ∈ J.carrier)
include hp

/-- `g(α,Y) = k₁(Y) - ζ(Y)`, from the frame lemma of `st:A-exact:frame`. -/
theorem alpha_pair (Y : Space) :
    D.slice p (alpha P p θ) Y = k₁ P p θ Y - zeta P p θ Y := by
  let q : J × Space := (⟨p.1,hp⟩,p.2)
  obtain ⟨X,hX⟩ := (incl_invertible q).surjective ((0:ℝ),Y)
  have hr := (related P θ q).2
  have hl := jet_laws (nullSetting P θ) (null_optical P θ) q
  have h := congrArg (fun Z => (jet (nullSetting P θ) q).g Z X)
    (alpha_vectors (nullSetting P θ) (null_optical P θ) q)
  have h₁ : (jet (nullSetting P θ) q).g (HessianProjection.alpha (nullSetting P θ) q) X =
      D.slice p (alpha P p θ) Y := by
    refine (hr.g _ X).trans ((congrArg₂ (fun Z W : Event => D.metric p Z W)
      (null_alpha P θ q) hX).trans (D.space_space _ _ _))
  have h₂ : (jet (nullSetting P θ) q).kappa X = k₁ P p θ Y := by
    refine (hr.kappa X).trans ((congrArg (fun Z : Event => (P.jet p θ).kappa Z) hX).trans ?_)
    change (P.jet p θ).k (P.N p θ) (P.proj p θ (0,Y)) = _
    rw [proj_slice]
    rfl
  have h₃ : (jet (nullSetting P θ) q).zeta X = zeta P p θ Y :=
    (hr.zeta X).trans (congrArg (fun Z : Event => (P.jet p θ).zeta Z) hX)
  rw [← h₁,← h₂,← h₃]
  refine h.trans ?_
  change (jet (nullSetting P θ) q).g ((jet (nullSetting P θ) q).sharp _ -
    (jet (nullSetting P θ) q).sharp _) X = _
  rw [map_sub,sub_apply,hl.sharp_pair,hl.sharp_pair]

/-- `α = k₁^♯ - ζ^♯ = -∇_P log b`. -/
theorem alpha_torsion : alpha P p θ = raise D p (k₁ P p θ) - raise D p (zeta P p θ) ∧
    alpha P p θ = -projN P p θ (D.grad p fun q => Real.log (P.b q θ)) := by
  have hs : ∀ X X' : Space, (∀ Y, D.slice p X Y = D.slice p X' Y) → X = X' := fun X X' h =>
    (slice_invertible hp).injective (ContinuousLinearMap.ext h)
  constructor
  · refine hs _ _ fun Y => ?_
    rw [alpha_pair P θ hp,map_sub,sub_apply,raise_pair hp,raise_pair hp]
  · refine hs _ _ fun Y => ?_
    have h₁ : D.slice p (D.grad p fun q => Real.log (P.b q θ)) (projN P p θ Y) =
        screenD P p θ (fun q => Real.log (P.b q θ)) Y :=
      (D.grad_pair hp _ _).trans (diff_slice (P.smooth_logb (mem_univ θ)) hp D _).symm
    rw [alpha_pair P θ hp,zeta_eq P Y,map_neg,neg_apply,projN_symm P hp,h₁]
    ring

end Acceleration

end Curvature.Optical.Canonical
