import Curvature.Optical.Massive.FaceTraces.Core
import Curvature.Optical.Massive.Slice

/-!
# Uniform constants for the corrected inverse

For `st:fd110-1:face-traces`, choose a common positive threshold
before the face, the two real covectors and the endomorphism.
Combine the pointwise and integrated conclusions for the same
operator and the same paths.
-/

open Filter MeasureTheory Set TopologicalSpace Module Manifold
open scoped ENNReal ContDiff Topology InnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Optical.Massive.FaceTraces

open Sharp (X Cutoff)
open Sobolev (L2Class Hs Gradient)
open Slice (half ChartEstimate)
open Graph (read Models)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 650000

universe w u v

variable {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] {C₀ h η C K s b m r B₀ c : ℝ} {D : Block W}

def CovectorData.enlarge (z : CovectorData s b) (he : b ≤ r) : CovectorData s r where
  z := z.z
  continuous := z.continuous
  smooth := z.smooth
  half t := (z.half t).trans he
  one := z.one
  mem := z.mem
  ae := z.ae
  bound := z.bound.trans (ENNReal.ofReal_le_ofReal he)

omit [FiniteDimensional ℂ W] in
theorem Integrated.mono {v g u w : Time s → H (G W)} {A R : ℝ}
    (hi : Integrated v g u w A) (hle : A ≤ R) : Integrated v g u w R := by
  obtain ⟨i,j,k,l,hi,hj,hk,hl,he,hb⟩ := hi
  exact ⟨i,j,k,l,hi,hj,hk,hl,he,hb.trans (ENNReal.ofReal_le_ofReal hle)⟩

def cost (D : Block W) (C₀ C K b : ℝ) :=
  max (max 4 (LCost C b)) (max (supLoss W K b) (finishCost D C₀ C b * (1+supLoss W K b)))

omit [CompleteSpace W] in
theorem cost_ge (D : Block W) : 4 ≤ cost D C₀ C K b :=
  (le_max_left _ _).trans (le_max_left _ _)

structure Estimates {F : Family C₀ h η s} {M : ∀ t, Models D (F.slice t) C}
    {Λ : G W →L[ℂ] G W} {z : CovectorData s b} (S : System F M Λ z)
    (z' : CovectorData s b) (d : Data s W m) (A : ℝ) : Prop where
  solution : Continuous (S.solution d)
  gradient : Continuous (S.gradient d)
  corrected : Continuous (S.correctedGradient d)
  sup : ∀ t, Pointwise (S.solution d t) (S.gradient d t) (S.correctedGradient d t) A
  bulk : Integrated (S.gradient d) (S.correctedGradient d)
    (fun t => tensor (z.z t) (S.solution d t)) (fun t => tensor (z'.z t) (S.solution d t)) A

structure Conclusion {F : Family C₀ h η s} {M : ∀ t, Models D (F.slice t) C}
    {Λ : G W →L[ℂ] G W} {z : CovectorData s b} (S : System F M Λ z)
    (z' : CovectorData s b) (R : ℝ) : Prop where
  field : Strong (fun t => L (M t) Λ (z.z t)) R
  inverse : Strong (fun t => (S.inverse t).toContinuousLinearMap) R
  shift : ∀ t (v : V W), (S.inverse t).symm v =
    D.A.compLpL 2 volume (L (M t) Λ (z.z t) v) + Complex.I • Hs.physical zero_le_one v
  estimates : ∀ {m : ℝ}, 0 ≤ m → ∀ d : Data s W m, Estimates S z' d (R*m)

variable {E : Type u} {N : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
    (F : Face C₀ h η s E N) (hc : h + η ≤ (2*C₀)⁻¹)

theorem conclusion (χ : Cutoff) (hd : D.Clifford) (hC : 1 ≤ C) (hK : 1 ≤ K) (hb : 1 ≤ b)
    (M : ∀ t, Models D ((F.family hc).slice t) C)
    (M' : ∀ t, Models D.extra ((F.family hc).slice t) C)
    (he : ∀ t, ChartEstimate (M t) K)
    (Λ : G W →L[ℂ] G W) (hΛ : ‖Λ‖ ≤ 2) (z z' : CovectorData s b)
    (hz : ∀ t, loss W K * ‖z.z t‖ ≤ 1/2) (hr : cost D C₀ C K b ≤ r) :
    ∃ S : System (F.family hc) M Λ z, Conclusion S z' r := by
  choose T hT using fun t => correct (M t) Λ χ hd hΛ (he t) (z.z t) (hz t)
  let S : System (F.family hc) M Λ z := ⟨T,hT⟩
  have hb' := zero_le_one.trans hb
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hr
  obtain ⟨hi,hl⟩ := max_le_iff.mp h₁
  obtain ⟨hp,hq⟩ := max_le_iff.mp h₂
  refine ⟨S,(L_strong _ _ _ _ (zero_le_one.trans hC) hΛ hb').mono hl,
    S.inverse_strong.mono hi,S.inverse_shift hd,?_⟩
  intro m hm d
  have hh := S.pointwise d χ hK he hΛ hb'
  refine ⟨S.solution_continuous d,S.gradient_continuous d (zero_le_one.trans hC),
    S.correctedGradient_continuous d (zero_le_one.trans hC) hΛ hb',
    fun t => (hh t).mono (mul_le_mul_of_nonneg_right hp hm),?_⟩
  exact (System.integrated F hc S d z' hd hC M' hΛ hb' hm
    (supLoss_nonneg hK hb') hh).mono (mul_le_mul_of_nonneg_right hq hm)

include F in
theorem covector_le (hb : 1 ≤ b) : b*η ≤ b :=
  mul_le_of_le_one_right (zero_le_one.trans hb)
    ((F.slices ⟨0,left_mem_Icc.mpr F.time.1.le⟩).size.2)

def OnFaces (C₀ c C b r : ℝ) (D : Block W) : Prop :=
  ∀ {E : Type u} {N : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
    {h η s : ℝ} (F : Face C₀ h η s E N) (hc : h + η ≤ (2*C₀)⁻¹),
    h + η ≤ c → ∃ M : ∀ t, Models D ((F.family hc).slice t) C,
      ∀ (Λ : G W →L[ℂ] G W), ‖Λ‖ ≤ 2 → ∀ z z' : CovectorData s (b*η),
      ∃ (y y' : CovectorData s b) (S : System (F.family hc) M Λ y),
        y.z = z.z ∧ y'.z = z'.z ∧ Conclusion S y' r

theorem onFaces (χ : Cutoff) (hd : D.Clifford) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hb : 1 ≤ b) (H : Slice.Transfer.Supply C₀ c C K D) (hr : cost D C₀ C K b ≤ r)
    {d : ℝ} (hdc : d ≤ c) (hds : d ≤ (1/2)/(loss W K*b)) :
    OnFaces.{w,u,v} C₀ d C b r D := by
  intro E N _ _ _ _ _ _ h η s F hc he
  choose M M' hm using fun t => H ((F.family hc).slice t) (he.trans hdc)
  refine ⟨M,fun Λ hΛ z z' => ?_⟩
  have hη : η ≤ (1/2)/(loss W K*b) :=
    (le_add_of_nonneg_left ((F.slices ⟨0,left_mem_Icc.mpr F.time.1.le⟩).ray.1)).trans
      (he.trans hds)
  have ht := loss_pos (W := W) (K := K)
  rw [le_div_iff₀ (by positivity),mul_comm, mul_assoc] at hη
  have hy : ∀ t, loss W K * ‖z.z t‖ ≤ 1/2 :=
    fun t => (mul_le_mul_of_nonneg_left (z.half t) ht.le).trans hη
  have hl := covector_le F hb
  obtain ⟨S,hS⟩ := conclusion F hc χ hd hC hK hb M M' hm Λ hΛ (z.enlarge hl) (z'.enlarge hl) hy hr
  exact ⟨z.enlarge hl,z'.enlarge hl,S,rfl,rfl,hS⟩

theorem uniform (χ : Cutoff) (h₀ : 1 ≤ C₀) (hb : 1 ≤ b) :
    ∃ c C r : ℝ, 0 < c ∧ c ≤ (2*C₀)⁻¹ ∧ 1 ≤ C ∧ 1 ≤ r ∧
      OnFaces.{0,u,v} C₀ c C b r block₁ ∧ OnFaces.{0,u,v} C₀ c C b r block₂ := by
  obtain ⟨c,C,K,hc,hle,hC,hK,h₁,h₂⟩ := Slice.supply_both χ h₀
  let a := (1/2)/(loss W₁ K * b)
  let a' := (1/2)/(loss W₂ K * b)
  have h₁' := loss_pos (W := W₁) (K := K)
  have h₂' := loss_pos (W := W₂) (K := K)
  have ha : 0 < a := by unfold a; positivity
  have ha' : 0 < a' := by unfold a'; positivity
  refine ⟨min c (min a a'),C,max (cost block₁ C₀ C K b) (cost block₂ C₀ C K b),
    lt_min hc (lt_min ha ha'),(min_le_left _ _).trans hle,hC,
    (by norm_num : (1:ℝ) ≤ 4).trans ((cost_ge _).trans (le_max_left _ _)),?_,?_⟩
  · exact onFaces χ clifford₁ hC hK hb h₁ (le_max_left _ _) (min_le_left _ _)
      ((min_le_right _ _).trans (min_le_left _ _))
  exact onFaces χ clifford₂ hC hK hb h₂ (le_max_right _ _) (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_right _ _))

end Curvature.Optical.Massive.FaceTraces
