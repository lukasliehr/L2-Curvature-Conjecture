import Curvature.Optical.PlaneEnergy
import Curvature.Optical.Planar.Transition

/-!
# Metric compatibility in all covariant slots

For the first screen energy, the time connection and the Levi-Civita
connection of a section enter the coordinate components in the same way.
Differentiating the inverse metric gives two connection matrices, which
cancel the corrections of the two tensors in every slot at once.
-/

open Filter Module Set
open scoped ContDiff Topology Matrix
noncomputable section

namespace Curvature.Optical.PlaneEnergy

open Sharp (X)
open Sharp.Frame (basis SlabField Smooth Regular)
open Sharp.Frame.Spatial (array)
open Planar (Base strip Variation)
open Heat.Plane (Comparable Mat)
open Tensor (Entries powerMatrix infinitesimal powerDifferential covar frameMatrix)

variable {S : Set ℝ} {t : ℝ} {r : ℕ}

/-- Contract two covariant component lists in every slot. -/
def contraction (N : Mat) (U V : Entries (Fin 2) 0 r) : ℝ :=
  (U * powerMatrix r N * Vᵀ) Fin.elim0 Fin.elim0

theorem contraction_apply (N : Mat) (U V : Entries (Fin 2) 0 r) :
    contraction N U V = ∑ I, ∑ J, U Fin.elim0 I * V Fin.elim0 J * ∏ a, N (I a) (J a) := by
  simp only [contraction,Matrix.mul_apply,Matrix.transpose_apply,powerMatrix,Matrix.of_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem inverse_variation (hu : UniqueDiffWithinAt ℝ S t) {G N : ℝ → Mat}
    {D Γ : Mat} (hi : ∀ q, G q * N q = 1) (hG : Variation S t G (Γᵀ * G t + G t * Γ))
    (hN : Variation S t N D) : Variation S t N (N t * -Γᵀ - Γ * N t) := by
  have h₀ : (Γᵀ * G t + G t * Γ) * N t + G t * D = 0 := by
    ext i j
    have h := (hG.mul hN) i j
    simp only [hi] at h
    exact (h.derivWithin hu).symm.trans
      ((hasDerivWithinAt_const t S ((1:Mat) i j)).derivWithin hu)
  have hc : N t * G t = 1 := mul_eq_one_comm.mp (hi t)
  have h := congrArg (N t * ·) h₀
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_zero,← Matrix.mul_assoc,hc,
    Matrix.one_mul] at h
  rw [Matrix.mul_assoc (N t * Γᵀ),hi t,Matrix.mul_one] at h
  have he : D = N t * -Γᵀ - Γ * N t := by
    rw [Matrix.mul_neg,← sub_eq_zero,← h]
    abel
  exact he ▸ hN

theorem contraction_variation {N : ℝ → Mat} {Γ : Mat} {U V : ℝ → Entries (Fin 2) 0 r}
    {D E : Entries (Fin 2) 0 r} (hN : Variation S t N (N t * -Γᵀ - Γ * N t))
    (hU : Variation S t U D) (hV : Variation S t V E) :
    HasDerivWithinAt (fun q => contraction (N q) (U q) (V q))
      (contraction (N t) (covar Γ (U t) D) (V t) + contraction (N t) (U t) (covar Γ (V t) E))
      S t := by
  have hV' : Variation S t (fun q => (V q)ᵀ) Eᵀ := fun i j => hV j i
  have h := ((hU.mul (hN.connection_power r)).mul hV') Fin.elim0 Fin.elim0
  refine h.congr_deriv ?_
  have h₀ : infinitesimal 0 Γ = 0 := by
    ext
    simp [infinitesimal,powerDifferential]
  rw [contraction,contraction,← Matrix.add_apply]
  refine congrFun (congrFun ?_ _) _
  simp only [covar,h₀,Matrix.zero_mul,add_zero,Tensor.infinitesimal_neg,
    Tensor.infinitesimal_transpose,Matrix.transpose_sub,Matrix.transpose_mul,Matrix.mul_sub,
    Matrix.sub_mul,Matrix.add_mul,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
  abel

variable {K s : ℝ}

/-- The flat map of a section, on the plane itself. -/
def sectionFlat (P : Comparable K) (x : X) : X ≃ₗ[ℝ] Dual ℝ X := P.riemannian.flat x

theorem pair_formula (P : Comparable K) (x : X) (U V : Tensor X 0 r) :
    Tensor.metricPair (sectionFlat P x) 0 r U V =
      contraction (P.matrix x)⁻¹ (array basis U) (array basis V) := by
  have hb (i : Fin 2) : basis i = Sobolev.axis i := by simp [basis,Sobolev.axis]
  have hs : ∀ v w, sectionFlat P x v w = sectionFlat P x w v := P.symm x
  have hm : Matrix.of (fun i j => sectionFlat P x (basis i) (basis j)) = P.matrix x := by
    ext i j
    rw [Matrix.of_apply,hb,hb]
    rfl
  rw [Tensor.metricPair_components basis _ hs,hm,contraction_apply]
  simp only [Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0,
    Finset.univ_eq_empty (α := Fin 0),Finset.prod_empty,one_mul,array,Matrix.of_apply]

/-- Differentiate along a curve of sections, positions and tensors. Only the
metric derivative of the matrix `A` at the given parameter is used. -/
theorem moving_pair (hu : UniqueDiffWithinAt ℝ S t) {P : ℝ → Comparable K} {y : ℝ → X}
    {A : X →L[ℝ] X} {U V : ℝ → Tensor X 0 r} {D E : Entries (Fin 2) 0 r} {N : Mat}
    (hg : ∀ v w, HasDerivWithinAt (fun q => (P q).g (y q) v w)
      ((P t).g (y t) (A v) w + (P t).g (y t) v (A w)) S t)
    (hN : Variation S t (fun q => ((P q).matrix (y q))⁻¹) N)
    (hU : Variation S t (fun q => array basis (U q)) D)
    (hV : Variation S t (fun q => array basis (V q)) E) :
    HasDerivWithinAt (fun q => Tensor.metricPair (sectionFlat (P q) (y q)) 0 r (U q) (V q))
      (contraction ((P t).matrix (y t))⁻¹ (covar (frameMatrix basis A) (array basis (U t)) D)
          (array basis (V t)) +
        contraction ((P t).matrix (y t))⁻¹ (array basis (U t))
          (covar (frameMatrix basis A) (array basis (V t)) E)) S t := by
  have hb (i : Fin 2) : basis i = Sobolev.axis i := by simp [basis,Sobolev.axis]
  have hm (q) (i j) : (P q).matrix (y q) i j = (P q).g (y q) (basis i) (basis j) := by
    rw [hb,hb]
    rfl
  have hG : Variation S t (fun q => (P q).matrix (y q))
      ((frameMatrix basis A)ᵀ * (P t).matrix (y t) + (P t).matrix (y t) * frameMatrix basis A) := by
    intro i j
    simp only [hm]
    refine (hg (basis i) (basis j)).congr_deriv ?_
    rw [Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply]
    simp only [Matrix.transpose_apply,Tensor.frameMatrix_apply,Basis.dualBasis_apply,hm]
    congr 1
    · conv_lhs => rw [← basis.sum_repr (A (basis i))]
      simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
    · conv_lhs => rw [← basis.sum_repr (A (basis j))]
      simp only [map_sum,map_smul,smul_eq_mul,mul_comm]
  have hi (q) : (P q).matrix (y q) * ((P q).matrix (y q))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((P q).det_pos (y q)).ne'.isUnit
  simp only [pair_formula]
  exact contraction_variation (inverse_variation hu hi hG hN) hU hV

variable (H : PlaneEnergy K s) {F G : SlabField 0 r}

/-- The section pairing of two covariant tensor fields. -/
def pair (F G : SlabField 0 r) (z : Base) : ℝ := Tensor.metricPair (H.flat z) 0 r (F z) (G z)

theorem pair_contraction (F G : SlabField 0 r) (z : Base) :
    H.pair F G z = contraction ((H.P z.1).matrix z.2)⁻¹ (array basis (F z)) (array basis (G z)) :=
  pair_formula (H.P z.1) z.2 (F z) (G z)

theorem pair_smooth (hf : Smooth s F) (hg : Smooth s G) :
    ContDiffOn ℝ ∞ (H.pair F G) (strip s) := by
  simp only [funext (H.pair_contraction F G),contraction_apply]
  exact ContDiffOn.sum fun I _ => ContDiffOn.sum fun J _ =>
    ((hf Fin.elim0 I).mul (hg Fin.elim0 J)).mul (contDiffOn_prod fun _ _ => H.inverse_smooth _ _)

theorem time_pair (hf : Smooth s F) (hg : Smooth s G) (ht : t ∈ Icc 0 s) (x : X) :
    HasDerivWithinAt (fun q => H.pair F G (q,x))
      (H.pair (H.Dt F) G (t,x) + H.pair F (H.Dt G) (t,x)) (Icc 0 s) t := by
  have hc (U : SlabField 0 r) : array basis (H.Dt U (t,x)) =
      covar (frameMatrix basis (H.A (t,x))) (array basis (U (t,x)))
        (Matrix.of fun i j => derivWithin
          (fun q => Tensor.components basis 0 r (U (q,x)) (i,j)) (Icc 0 s) t) := by
    ext i j
    rw [array,Matrix.of_apply,Dt,SectionCurl.Dt,LinearEquiv.apply_symm_apply]
  have hv {U : SlabField 0 r} (hU : Smooth s U) : Variation (Icc 0 s) t
      (fun q => array basis (U (q,x))) (Matrix.of fun i j => derivWithin
        (fun q => Tensor.components basis 0 r (U (q,x)) (i,j)) (Icc 0 s) t) :=
    fun i j => Planar.Geometry.time_derivative (hU i j) ht x
  rw [H.pair_contraction,H.pair_contraction,hc,hc]
  exact moving_pair (uniqueDiffOn_Icc H.time.1 t ht) (P := H.P) (y := fun _ => x)
    (fun v w => H.compatible t ht x v w)
    (N := Matrix.of fun i j => derivWithin (fun q => ((H.P q).matrix x)⁻¹ i j) (Icc 0 s) t)
    (fun i j => Planar.Geometry.time_derivative (H.inverse_smooth i j) ht x) (hv hf) (hv hg)

end Curvature.Optical.PlaneEnergy
