import Curvature.Aggregation.AssembledError.Product
import Curvature.FIO.Face.Regular
import Curvature.Optical.PhaseSlab.ScreenFields

/-!
# The Hermitian observer length of complex covectors

For `st:zp-s147:errors`. The length dual to `h_T = g + 2T♭ ⊗ T♭` of a complex covector satisfies
`|Z|² = |Z(T)|² + ∑_a |Z(e_a)|²` in every orthonormal slice frame. The projection to the spatial
covector does not increase it. On `[0,S] × ℝ³` a smooth orthonormal frame `(T,E₁,E₂,E₃)`
identifies the complex covectors at a point with `ℂ⁴`, isometrically and smoothly up to the caps.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Aggregation.AssembledError

open Angular (Space)
open Observer (OrthoFrame)
open Optical.AngularGeometry
open Optical.Buffer (SliceFrame vector_contDiff)
open Optical.NormalData (Event)
open Optical.PhaseSlab (adapted_frame exists_slice_frame observer size size_add size_eq_zero
  size_nonneg size_smul size_sq)
open Optical.Slab (side)

section Length

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] (D : NormalSlab J E M)
    {p : ℝ × M}

/-- The observer length of a complex covector, for the norm dual to `h_T`. -/
def covLength (p : ℝ × M) (Z : (ℝ × E) →L[ℝ] ℂ) : ℝ :=
  size D p ((continuousMultilinearCurryFin1 ℝ (ℝ × E) ℂ).symm Z)

/-- The length of a spatial covector, for the norm dual to `g_t`. It is the observer length of the
covector that vanishes on `T`. -/
def spatialLength (p : ℝ × M) (ζ : E →L[ℝ] ℂ) : ℝ := covLength D p (ζ.comp (.snd ℝ ℝ E))

theorem covLength_nonneg (p : ℝ × M) (Z : (ℝ × E) →L[ℝ] ℂ) : 0 ≤ covLength D p Z :=
  size_nonneg D _

theorem covLength_add (p : ℝ × M) (Z W : (ℝ × E) →L[ℝ] ℂ) :
    covLength D p (Z + W) ≤ covLength D p Z + covLength D p W := by
  rw [covLength,map_add]
  exact size_add D _ _

theorem covLength_eq_zero (p : ℝ × M) (Z : (ℝ × E) →L[ℝ] ℂ) : covLength D p Z = 0 ↔ Z = 0 :=
  (size_eq_zero D _).trans (map_eq_zero_iff _ (LinearIsometryEquiv.injective _))

variable {D} (hp : p.1 ∈ J.carrier)
include hp

/-- The length in an orthonormal basis for the observer metric. -/
theorem covLength_basis {b : Basis (Fin 4) ℝ (ℝ × E)}
    (hb : OrthoFrame (observer D p).toBilinForm b) (Z : (ℝ × E) →L[ℝ] ℂ) :
    covLength D p Z ^ 2 = ∑ i, ‖Z (b i)‖ ^ 2 := by
  rw [covLength,size_sq D hp hb]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4)) _ _ fun I => rfl

/-- The length in the normal and an orthonormal slice frame. -/
theorem covLength_frame {c : Basis (Fin 3) ℝ E} (hc : OrthoFrame (D.slice p).toBilinForm c)
    (Z : (ℝ × E) →L[ℝ] ℂ) :
    covLength D p Z ^ 2 = ‖Z (D.T p)‖ ^ 2 + ∑ i, ‖Z (0,c i)‖ ^ 2 := by
  obtain ⟨b,h₀,hs,hb⟩ := adapted_frame D hp hc
  rw [covLength_basis hp hb,Fin.sum_univ_succ,h₀]
  simp only [hs]

theorem spatialLength_frame {c : Basis (Fin 3) ℝ E} (hc : OrthoFrame (D.slice p).toBilinForm c)
    (ζ : E →L[ℝ] ℂ) : spatialLength D p ζ ^ 2 = ∑ i, ‖ζ (c i)‖ ^ 2 := by
  rw [spatialLength,covLength_frame hp hc]
  have h : (ζ.comp (.snd ℝ ℝ E)) (D.T p) = 0 := map_zero ζ
  rw [h,norm_zero,zero_pow two_ne_zero,zero_add]
  rfl

/-- The square of the length is the sum of the normal and the spatial parts. -/
theorem covLength_split (Z : (ℝ × E) →L[ℝ] ℂ) : covLength D p Z ^ 2 =
    ‖Z (D.T p)‖ ^ 2 + spatialLength D p (Z.comp (.inr ℝ ℝ E)) ^ 2 := by
  obtain ⟨c,hc⟩ := exists_slice_frame D hp
  rw [covLength_frame hp hc,spatialLength_frame hp hc]
  rfl

/-- Projection to the spatial differential does not increase the length. -/
theorem spatialLength_le (Z : (ℝ × E) →L[ℝ] ℂ) :
    spatialLength D p (Z.comp (.inr ℝ ℝ E)) ≤ covLength D p Z := by
  refine le_of_sq_le_sq ?_ (covLength_nonneg D p Z)
  rw [covLength_split hp Z]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem covLength_smul (a : ℂ) (Z : (ℝ × E) →L[ℝ] ℂ) :
    covLength D p (a • Z) = ‖a‖ * covLength D p Z := by
  obtain ⟨c,hc⟩ := exists_slice_frame D hp
  refine (sq_eq_sq₀ (covLength_nonneg D p _)
    (mul_nonneg (norm_nonneg a) (covLength_nonneg D p Z))).mp ?_
  rw [mul_pow,covLength_frame hp hc,covLength_frame hp hc,mul_add,Finset.mul_sum]
  simp only [smul_apply,smul_eq_mul,norm_mul,mul_pow]

end Length

section Frame

variable {J : Time.Domain} {D : NormalSlab J Space Space} (F : SliceFrame D) {p : Event}

/-- The four entries `Z(T)`, `Z(E_i)` of a complex covector. -/
def entries (p : Event) : (Event →L[ℝ] ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4) where
  toFun Z := WithLp.toLp 2 fun a => Z (F.vec a p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem entries_apply (Z : Event →L[ℝ] ℂ) (a : Fin 4) : entries F p Z a = Z (F.vec a p) := rfl

/-- The dual frame, `(nX⁰, g_t(E_i,X'))` on a vector `X = (X⁰,X')`. -/
def coframe (p : Event) : Fin 4 → Event →L[ℝ] ℂ :=
  Fin.cons (Complex.ofRealCLM.comp (D.n p • .fst ℝ ℝ Space)) fun i =>
    Complex.ofRealCLM.comp ((D.slice p (F.E i p)).comp (.snd ℝ ℝ Space))

/-- The complex covector with four given entries. -/
def expand (p : Event) : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] Event →L[ℝ] ℂ where
  toFun w := ∑ a, w a • coframe F p a
  map_add' w w' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ =>
      (add_smul (w a : ℂ) (w' a : ℂ) (coframe F p a) :
        ((w a : ℂ) + (w' a : ℂ)) • coframe F p a = _)
  map_smul' c w := by
    rw [RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => mul_smul c (w a) _

theorem expand_apply (w : EuclideanSpace ℂ (Fin 4)) (X : Event) :
    expand F p w X = ∑ a, w a * coframe F p a X := by
  change (∑ a, w a • coframe F p a) X = _
  rw [sum_apply]
  rfl

section Point

variable (hp : p.1 ∈ J.carrier)
include hp

/-- In the slab the entries give the observer length. -/
theorem entries_norm (Z : Event →L[ℝ] ℂ) : ‖entries F p Z‖ = covLength D p Z := by
  obtain ⟨c,hc,ho⟩ := F.exists_basis_at hp
  refine (sq_eq_sq₀ (norm_nonneg _) (covLength_nonneg D p Z)).mp ?_
  rw [EuclideanSpace.norm_sq_eq,covLength_frame hp ho,Fin.sum_univ_succ]
  simp only [entries_apply,hc]
  rfl

/-- The coframe is dual to the frame. -/
theorem coframe_vec (a b : Fin 4) : coframe F p a (F.vec b p) = if a = b then 1 else 0 := by
  have hn := (D.positive p.1 hp p.2).ne'
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
  · rw [if_pos rfl]
    change ((D.n p * (D.n p)⁻¹ : ℝ) : ℂ) = 1
    rw [mul_inv_cancel₀ hn,Complex.ofReal_one]
  · rw [if_neg (Fin.succ_ne_zero j).symm]
    change ((D.n p * 0 : ℝ) : ℂ) = 0
    rw [mul_zero,Complex.ofReal_zero]
  · rw [if_neg (Fin.succ_ne_zero i)]
    change ((D.slice p (F.E i p) 0 : ℝ) : ℂ) = 0
    rw [map_zero,Complex.ofReal_zero]
  · change ((D.slice p (F.E i p) (F.E j p) : ℝ) : ℂ) = _
    rw [F.ortho p hp i j]
    simp only [Fin.succ_inj]
    split_ifs <;> simp

theorem entries_expand (w : EuclideanSpace ℂ (Fin 4)) : entries F p (expand F p w) = w := by
  ext b
  rw [entries_apply,expand_apply]
  simp [coframe_vec F hp]

theorem expand_entries (Z : Event →L[ℝ] ℂ) : expand F p (entries F p Z) = Z := by
  have h : entries F p (expand F p (entries F p Z) - Z) = 0 := by
    rw [map_sub,entries_expand F hp,sub_self]
  have h' := entries_norm F hp (expand F p (entries F p Z) - Z)
  rw [h,norm_zero] at h'
  exact sub_eq_zero.mp ((covLength_eq_zero D p _).mp h'.symm)

theorem expand_length (w : EuclideanSpace ℂ (Fin 4)) : covLength D p (expand F p w) = ‖w‖ := by
  rw [← entries_norm F hp,entries_expand F hp]

end Point

/-- The frame is smooth up to the caps. -/
theorem vec_contDiff (a : Fin 4) : ContDiffOn ℝ ∞ (F.vec a) (side J.carrier Space) :=
  vector_contDiff (F.vec_smooth a)

/-- The dual frame is continuous up to the caps. -/
theorem coframe_continuous (a : Fin 4) :
    ContinuousOn (fun p => coframe F p a) (side J.carrier Space) := by
  refine Fin.cases ?_ (fun i => ?_) a
  · have hn : ContinuousOn D.n (side J.carrier Space) := fun p hp =>
      (D.lapse_smoothWithin hp.1).continuousWithinAt
    change ContinuousOn (fun p : Event => Complex.ofRealCLM.comp
      (D.n p • ContinuousLinearMap.fst ℝ ℝ Space)) _
    exact continuousOn_const.clm_comp (hn.smul continuousOn_const)
  · have hg : ContinuousOn D.slice (side J.carrier Space) := fun p hp =>
      (D.slice_smoothWithin hp.1).continuousWithinAt
    have hE : ContinuousOn (F.E i) (side J.carrier Space) := by
      have h := (vec_contDiff F i.succ).continuousOn
      exact continuous_snd.comp_continuousOn h
    change ContinuousOn (fun p : Event => Complex.ofRealCLM.comp
      ((D.slice p (F.E i p)).comp (ContinuousLinearMap.snd ℝ ℝ Space))) _
    exact continuousOn_const.clm_comp ((hg.clm_apply hE).clm_comp continuousOn_const)

variable {A : Set Event}

/-- The entries of a continuous covector field are continuous. -/
theorem entries_continuous {Z : Event → Event →L[ℝ] ℂ} (hA : A ⊆ side J.carrier Space)
    (hZ : ContinuousOn Z A) : ContinuousOn (fun p => entries F p (Z p)) A :=
  (PiLp.continuous_toLp 2 fun _ : Fin 4 => ℂ).comp_continuousOn
    (continuousOn_pi.mpr fun a => hZ.clm_apply ((vec_contDiff F a).continuousOn.mono hA))

/-- The observer length of a continuous covector field is continuous. -/
theorem covLength_continuous {Z : Event → Event →L[ℝ] ℂ} (hA : A ⊆ side J.carrier Space)
    (hZ : ContinuousOn Z A) : ContinuousOn (fun p => covLength D p (Z p)) A := by
  obtain ⟨F⟩ := FIO.Face.exists_sliceFrame D
  exact (entries_continuous F hA hZ).norm.congr fun p hp => (entries_norm F (hA hp).1 _).symm

end Frame
end Curvature.Aggregation.AssembledError
