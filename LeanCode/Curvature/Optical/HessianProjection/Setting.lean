import Curvature.Optical.HessianProjection.Canonical
import Curvature.Optical.PhaseSlab.Measures

/-!
# The setting with two angles

Definition `st:PIV-B2:setting`. The structure `Setting` is the smooth maximal vacuum normal product
over `[0,T₀]` with its optical family. The remaining theorems are the assertions of the definition
at a point of a normal product, the time faces included. The slices, the clock and the comparison
with the null setting of `st:A-exact:notation` are in `HessianProjection.Slab`.
-/

open Filter Set Module Manifold IsManifold Function MeasureTheory
open scoped ContDiff Manifold Topology ComplexConjugate ENNReal
noncomputable section

namespace Curvature.Optical.Canonical

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab PhaseSlab
open Chart (Form Lin)
open Observer (OrthoFrame)
open Sequence.Bundle (formNorm formNorm_sq formNorm_independent formNorm_nonneg)

/-- The smooth maximal vacuum normal product over `[0,T₀]`, `0 < T₀ ≤ 1`, `0 < n ≤ 1`, with a smooth
optical family over the round sphere. The metric and the phases are smooth through both caps. -/
structure Setting (T₀ : ℝ) extends OpticalSlab T₀ Space where
  height_le : T₀ ≤ 1
  lapse_le : ∀ p : ℝ × Space, p.1 ∈ Icc 0 T₀ → slab.n p ≤ 1
  vacuum : slab.Vacuum
  maximal : slab.Maximal

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) {p : ℝ × M} {θ θ' : A}

/-! ### Lengths of spatial tensors -/

section Length

open Classical in
/-- An orthonormal frame of the slice at `p`. -/
def sliceBasis (D : NormalSlab J E M) (p : ℝ × M) : Basis (Fin 3) ℝ E :=
  if h : p.1 ∈ J.carrier then (exists_slice_frame D h).choose else
    finBasisOfFinrankEq ℝ E D.dimension

theorem sliceBasis_ortho (hp : p.1 ∈ J.carrier) :
    OrthoFrame (D.slice p).toBilinForm (sliceBasis D p) := by
  rw [sliceBasis,dif_pos hp]
  exact (exists_slice_frame D hp).choose_spec

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {r : ℕ}

/-- The length of a spatial covariant tensor with values in a Hilbert space, for instance `ℝ` or
`ℂ`. -/
def len (D : NormalSlab J E M) (p : ℝ × M) (B : E [×r]→L[ℝ] V) : ℝ :=
  formNorm (sliceBasis D p) B.toMultilinearMap

theorem len_nonneg (B : E [×r]→L[ℝ] V) : 0 ≤ len D p B := formNorm_nonneg _

/-- In every orthonormal frame the length is the root of the sum of the squared components, with
complex moduli for complex components. -/
theorem len_frame (hp : p.1 ∈ J.carrier) {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Basis ι ℝ E}
    (he : OrthoFrame (D.slice p).toBilinForm e) (B : E [×r]→L[ℝ] V) :
    len D p B = √(∑ I : Fin r → ι, ‖B fun i => e (I i)‖ ^ 2) := by
  have h : formNorm e B.toMultilinearMap ^ 2 = ∑ I : Fin r → ι, ‖B fun i => e (I i)‖ ^ 2 :=
    formNorm_sq _
  rw [← h,Real.sqrt_sq (formNorm_nonneg _)]
  exact formNorm_independent (sliceBasis_ortho hp) he _

/-- The metric Hermitian pairing of complex spatial tensors, linear in the first slot. -/
def herm (D : NormalSlab J E M) (p : ℝ × M) (B C : E [×r]→L[ℝ] ℂ) : ℂ :=
  ∑ I : Fin r → Fin 3, B (fun i => sliceBasis D p (I i)) * conj (C fun i => sliceBasis D p (I i))

theorem herm_add (B B' C : E [×r]→L[ℝ] ℂ) : herm D p (B+B') C = herm D p B C + herm D p B' C := by
  simp only [herm,add_apply,add_mul,Finset.sum_add_distrib]

theorem herm_smul (c : ℂ) (B C : E [×r]→L[ℝ] ℂ) : herm D p (c • B) C = c * herm D p B C := by
  simp only [herm,smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

theorem herm_conj (B C : E [×r]→L[ℝ] ℂ) : conj (herm D p B C) = herm D p C B := by
  simp only [herm,map_sum,map_mul,Complex.conj_conj]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem herm_self (B : E [×r]→L[ℝ] ℂ) : herm D p B B = (len D p B ^ 2 : ℝ) := by
  rw [len,formNorm_sq,herm,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rfl

end Length

/-! ### One phase -/

section Phase

theorem projN_symm (hp : p.1 ∈ J.carrier) (Y Z : E) :
    D.slice p (projN P p θ Y) Z = D.slice p Y (projN P p θ Z) := by
  rw [projN_apply,projN_apply,map_sub,map_sub,map_smul,map_smul,sub_apply,smul_apply,
    slice_symm D hp (PhaseSlab.normal P p θ) Z,smul_eq_mul,smul_eq_mul,mul_comm]

/-- The endomorphism of a two-tensor exists and is unique. -/
theorem endo_pair (hp : p.1 ∈ J.carrier) (B : Form E) (Y Z : E) :
    D.slice p (endo D p B Y) Z = B Y Z :=
  DFunLike.congr_fun ((slice_invertible hp).self_apply_inverse (B Y)) Z

theorem endo_unique (hp : p.1 ∈ J.carrier) {B : Form E} {C : Lin E E}
    (hC : ∀ Y Z, D.slice p (C Y) Z = B Y Z) : C = endo D p B :=
  ContinuousLinearMap.ext fun Y => (slice_invertible hp).injective <|
    ContinuousLinearMap.ext fun Z => (hC Y Z).trans (endo_pair hp B Y Z).symm

variable [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)
include hp hθ

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] in
/-- `b = (Tu)⁻¹ > 0`, `N = -b∇u`, `L = T+N`, `L̲ = T-N` and `-(Tu)²+|∇u|² = 0`. -/
theorem phase_fields : 0 < P.b p θ ∧ P.b p θ = (D.rate p (P.phase θ))⁻¹ ∧
    PhaseSlab.normal P p θ = -(P.b p θ • P.gradU p θ) ∧
    P.L p θ = D.T p + (0,PhaseSlab.normal P p θ) ∧
    P.B p θ = D.T p - (0,PhaseSlab.normal P p θ) ∧
    -(D.rate p (P.phase θ))^2 + D.slice p (P.gradU p θ) (P.gradU p θ) = 0 :=
  ⟨P.b_pos hp hθ,rfl,rfl,rfl,rfl,by
    have h := P.rate_sq hp hθ
    rw [h]
    exact neg_add_cancel _⟩

omit hp hθ [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] in
/-- `d = k(N,N)-N(log n)`. -/
theorem d_eq : (P.jet p θ).d = D.k p (PhaseSlab.normal P p θ) (PhaseSlab.normal P p θ) -
    diff J (fun q => Real.log (D.n q)) p (0,PhaseSlab.normal P p θ) := rfl

omit [IsManifold 𝓘(ℝ,G) ∞ A] in
/-- The spatial phase covector is `-b⁻¹N^♭`, so the level has the tangent plane `N^⊥`. -/
theorem covector (Y : E) : dx P p θ Y = -((P.b p θ)⁻¹ * D.slice p (PhaseSlab.normal P p θ) Y) ∧
    (dx P p θ Y = 0 ↔ D.slice p (PhaseSlab.normal P p θ) Y = 0) := by
  have hb := (P.b_pos hp hθ).ne'
  rw [normal_pair P hp]
  constructor
  · field_simp
  · rw [neg_eq_zero,mul_eq_zero,or_iff_right hb]

/-- `Π` is the orthogonal projection onto the tangent plane `N^⊥`. -/
theorem projection (Y : E) : D.slice p (projN P p θ Y) (PhaseSlab.normal P p θ) = 0 ∧
    (D.slice p Y (PhaseSlab.normal P p θ) = 0 → projN P p θ Y = Y) ∧
    projN P p θ (projN P p θ Y) = projN P p θ Y :=
  ⟨projN_normal P hp hθ Y,projN_eq P,projN_zero P hp hθ Y⟩

/-- An orthonormal frame of the tangent plane. -/
theorem exists_plane_frame : ∃ e : Fin 2 → E, (∀ B, D.slice p (e B)
    (PhaseSlab.normal P p θ) = 0) ∧ ∀ B C, D.slice p (e B) (e C) = if B = C then 1 else 0 := by
  obtain ⟨e,he⟩ := exists_frame P hp hθ
  have h₀ (B : Fin 2) : (e B).1 = 0 := by
    have h' : D.metric p (e B) (D.T p) = 0 := (he.mem B).1
    rw [metric_slice] at h'
    have hn := (D.positive p.1 hp p.2).ne'
    simpa [NormalSlab.T,hn] using h'
  have hm (X Y : ℝ × E) (hX : X.1 = 0) : D.metric p X Y = D.slice p X.2 Y.2 := by
    rw [metric_slice,hX]
    simp
  refine ⟨fun B => (e B).2,fun B => ?_,fun B C => (hm _ _ (h₀ B)).symm.trans (he.ortho B C)⟩
  have h := (he.mem B).2
  exact (hm _ (P.N p θ) (h₀ B)).symm.trans h

/-- `τ` is the trace of `χ` on the tangent plane. -/
theorem tau_plane {e : Fin 2 → E} (he : ∀ B, D.slice p (e B) (PhaseSlab.normal P p θ) = 0)
    (ho : ∀ B C, D.slice p (e B) (e C) = if B = C then 1 else 0) :
    tau P p θ = ∑ B, chi P p θ (e B) (e B) := by
  have hm (X Y : E) : D.metric p (0,X) (0,Y) = D.slice p X Y := by
    rw [metric_slice]
    simp
  have h : ScreenFrame P p θ fun B => ((0:ℝ),e B) :=
    ⟨fun B => ⟨by
      change D.metric p (0,e B) (D.T p) = 0
      rw [metric_slice]
      simp [NormalSlab.T],(hm _ _).trans (he B)⟩,fun B C => (hm _ _).trans (ho B C)⟩
  exact h.tau hp hθ

variable {Y Z : E}

omit hp hθ [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] in
/-- `χ(Y,Z) = 𝐠(𝐃_YL,Z)` on the tangent plane. -/
theorem chi_screen (hY : D.slice p Y (PhaseSlab.normal P p θ) = 0)
    (hZ : D.slice p Z (PhaseSlab.normal P p θ) = 0) :
    chi P p θ Y Z = D.metric p (D.cov p (fun q => P.L q θ) (0,Y)) (0,Z) := by
  change (P.jet p θ).chi (0,Y) (0,Z) = _
  rw [Jet.chi_apply]
  have h {W : E} (hW : D.slice p W (PhaseSlab.normal P p θ) = 0) :
      (P.jet p θ).proj (0,W) = (0,W) := (proj_slice P W).trans (congrArg _ (projN_eq P hW))
  rw [h hY,h hZ]
  rfl

/-- `ζ(Y) = 𝐠(𝐃_{L̲}L,Y)/2` on the tangent plane. -/
theorem zeta_screen (hY : D.slice p Y (PhaseSlab.normal P p θ) = 0) :
    zeta P p θ Y = 1/2 * D.metric p (D.cov p (fun q => P.L q θ) (P.B p θ)) (0,Y) := by
  have hl := P.laws hp hθ
  have h := congrArg (fun X => D.metric p X (0,Y)) hl.incoming
  have hL : D.metric p (P.L p θ) (0,Y) = 0 := by
    rw [metric_slice]
    have he : (P.L p θ).2 = PhaseSlab.normal P p θ := zero_add _
    rw [he,slice_symm D hp,hY]
    simp
  have hs : D.metric p ((P.jet p θ).sharp (P.jet p θ).zeta) (0,Y) = (P.jet p θ).zeta (0,Y) :=
    hl.sharp_pair _ _
  change D.metric p (D.cov p (fun q => P.L q θ) (P.B p θ)) (0,Y) = D.metric p
    ((P.jet p θ).nu • P.L p θ + (2:ℝ) • (P.jet p θ).sharp (P.jet p θ).zeta) (0,Y) at h
  rw [map_add,add_apply,map_smul,map_smul,smul_apply,smul_apply,hL,hs,smul_zero,zero_add,
    smul_eq_mul] at h
  rw [h]
  change (P.jet p θ).zeta (0,Y) = _
  ring

/-- The fields `χ, ζ, Θ, Ξ` are extended by the projection. -/
theorem extended (Y Z : E) : chi P p θ (projN P p θ Y) (projN P p θ Z) = chi P p θ Y Z ∧
    zeta P p θ (projN P p θ Y) = zeta P p θ Y ∧
    Theta P p θ (projN P p θ Y) (projN P p θ Z) = Theta P p θ Y Z ∧
    Xi P p θ (projN P p θ Y) = Xi P p θ Y := by
  have hl := P.laws hp hθ
  have h (W : E) : ((0:ℝ),projN P p θ W) = (P.jet p θ).proj (0,W) := (proj_slice P W).symm
  have hz : zeta P p θ (projN P p θ Y) = zeta P p θ Y := by
    change (P.jet p θ).zeta (0,projN P p θ Y) = (P.jet p θ).zeta (0,Y)
    rw [h,hl.zeta_proj]
  refine ⟨?_,hz,?_,?_⟩
  · change (P.jet p θ).chi (0,projN P p θ Y) (0,projN P p θ Z) = (P.jet p θ).chi (0,Y) (0,Z)
    rw [h,h,hl.chi_proj_left,hl.chi_proj_right]
  · change D.slice p (nablaN P p θ (projN P p θ (projN P p θ Y))) (projN P p θ (projN P p θ Z)) = _
    rw [projN_zero P hp hθ,projN_zero P hp hθ]
    rfl
  · change zeta P p θ (projN P p θ Y) + (1/2:ℝ) *
      D.slice p (alpha P p θ) (projN P p θ (projN P p θ Y)) = _
    rw [hz,projN_zero P hp hθ]
    rfl

/-- `∇N` is the derivative of the restriction of `N` for the connection of the slice metric. -/
theorem nablaN_slice (Y : E) : nablaN P p θ Y =
    nabla D hp (fun x => PhaseSlab.normal P (p.1,x) θ) p.2 Y :=
  covE_slice D hp (smooth_normal P hθ) Y

end Phase

/-- `γ(𝔞,Y) = Y(log n)`. -/
theorem logGrad_pair [IsManifold 𝓘(ℝ,E) ∞ M] (hp : p.1 ∈ J.carrier) (Y : E) :
    D.slice p (logGrad D p) Y = diff J (fun q => Real.log (D.n q)) p (0,Y) := by
  have hs : SmoothFunction J E fun q : ℝ × M => Real.log (D.n q) := fun χ hχ =>
    (D.smooth_lapse χ hχ).log fun _ hz => (D.lapseIn_pos ⟨hz.1.1,hz.2.2⟩).ne'
  exact (D.grad_pair hp _ Y).trans (diff_slice hs hp D Y).symm

omit [FiniteDimensional ℝ E] in
/-- The differential depends only on the values on the slab. -/
theorem diff_onSlab {f f' : ℝ × M → ℝ} (hf : ∀ q : ℝ × M, q.1 ∈ J.carrier → f q = f' q)
    (hp : p.1 ∈ J.carrier) : diff (E := E) J f p = diff J f' p :=
  fderivWithin_congr (fun _ hz => hf _ hz.1) (hf _ hp)

/-! ### The derivative of tensors -/

section Tensors

variable [IsManifold 𝓘(ℝ,E) ∞ M] {r : ℕ} {B : ℝ × M → E [×r]→L[ℝ] ℝ} {Y : Fin r → ℝ × M → E}

/-- The slice derivative satisfies the product rule in the spatial slots. For the zero extension
`B` of a primed screen tensor this is the derivative `∇'_X`. -/
theorem sliceD_rule (hB : SmoothSlots J B) (hY : ∀ i, SmoothVector J fun q => ((0:ℝ),Y i q))
    (hp : p.1 ∈ J.carrier) (X : E) : diff J (fun q => B q fun i => Y i q) p (0,X) =
      sliceD D p B X (fun i => Y i p) +
        ∑ i, B p (update (fun i => Y i p) i (covE D p (Y i) (0,X))) :=
  covS_rule (D := D) hB hY hp (0,X) (.id ℝ ℝ)

/-- The derivative of a screen tensor satisfies the product rule for the projected connection
`∇^P_XY = Π∇_XY` on fields tangent to the levels. -/
theorem tensorD_rule (hB : SmoothSlots J (barS P θ B))
    (hY : ∀ i, SmoothVector J fun q => ((0:ℝ),Y i q)) (hp : p.1 ∈ J.carrier)
    (hs : ∀ q : ℝ × M, q.1 ∈ J.carrier → ∀ i, projN P q θ (Y i q) = Y i q) {X : E}
    (hX : projN P p θ X = X) : diff J (fun q => B q fun i => Y i q) p (0,X) =
      tensorD P p θ B X (fun i => Y i p) +
        ∑ i, B p (update (fun i => Y i p) i (screenNabla P p θ (Y i) X)) := by
  have h := covS_rule (D := D) hB hY hp (0,X) (.id ℝ ℝ)
  have he : diff (E := E) J (fun q => B q fun i => Y i q) p =
      diff J (fun q => barS P θ B q fun i => Y i q) p :=
    diff_onSlab (fun q hq => (congrArg (B q) (funext fun i => hs q hq i)).symm) hp
  rw [he]
  refine h.trans (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_))
  · change covS D p (barS P θ B) (0,X) (fun i => Y i p) =
      covS D p (barS P θ B) (0,projN P p θ X) fun i => projN P p θ (Y i p)
    rw [hX]
    exact congrArg _ (funext fun i => (hs p hp i).symm)
  · refine congrArg (B p) (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      rw [update_self,update_self]
      rfl
    · rw [update_of_ne hj,update_of_ne hj]
      exact hs p hp j

end Tensors

end Curvature.Optical.Canonical
