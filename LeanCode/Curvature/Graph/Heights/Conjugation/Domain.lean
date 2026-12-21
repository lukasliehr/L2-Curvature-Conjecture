import Curvature.Graph.Heights.Conjugation.Basic

/-!
# Open domain of the conjugated expression

The spatial displacement is a parameter. Its inverse differential
is smooth on the invertible locus, and the coefficient domain is
imposed at every label in the closed ball.
-/

open Filter MeasureTheory Set TopologicalSpace IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold BoundedContinuousFunction Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Heights.Conjugation
open WaveAtlas (Layout Selection CollarParameters)
open Labels (Index)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {L : Layout Y p.r p.R p.N} {S : Selection p L}
    {i : Index S} (P : Ball S i)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

def invertible : Set Raw := {r | (P.linear r.1.2 r.1.1).IsInvertible}

def admissible (W : Set First) := invertible P ∩ first P ⁻¹' W

theorem invertible_open : IsOpen (invertible P) := by
  have hh : IsOpen {L : EndX | L.IsInvertible} := ContinuousLinearEquiv.isOpen
  exact hh.preimage (P.smooth_linear.continuous.comp
    (continuous_fst.snd.prodMk continuous_fst.fst))

theorem inverse_smooth :
    ContDiffOn ℝ ∞ (fun r : Raw => inverse P r.1.2 r.1.1) (invertible P) := by
  have hh : ContDiff ℝ ∞ (fun r : Raw => P.linear r.1.2 r.1.1) :=
    P.smooth_linear.comp (contDiff_fst.snd.prodMk contDiff_fst.fst)
  apply (invertible_open P).contDiffOn_iff.mpr
  intro r hr
  exact (show (P.linear r.1.2 r.1.1).IsInvertible from hr).contDiffAt_map_inverse.comp r
    hh.contDiffAt

theorem row_smooth : ContDiffOn ℝ ∞
    (fun r : Raw => row P r.1.2 r.1.1 r.2.2) (invertible P) :=
  contDiffOn_snd.snd.clm_comp (inverse_smooth P)

theorem first_smooth : ContDiffOn ℝ ∞ (first P) (invertible P) :=
  (P.smooth_move.comp_contDiffOn (contDiffOn_fst.snd.prodMk contDiffOn_fst.fst)).prodMk
    (contDiffOn_snd.fst.prodMk (row_smooth P))

theorem correction_smooth : ContDiffOn ℝ ∞
    (fun r : Raw => correction P r.1.2 r.1.1 r.2.2) (invertible P) :=
  (contDiffOn_clm_apply (𝕜 := ℝ) (E := X) (F := Slope)).mpr fun _ =>
    (contDiffOn_clm_apply (𝕜 := ℝ) (E := X) (F := ℝ)).mpr fun _ =>
      (row_smooth P).clm_apply (((P.smooth_secondMap.comp_contDiffOn
        (contDiffOn_fst.snd.prodMk contDiffOn_fst.fst)).clm_apply contDiffOn_const).clm_apply
          contDiffOn_const)

variable {W : Set First} {A : First → Hess →L[ℝ] ℝ} {B : First → ℝ}
    (hW : IsOpen W) (hA : ContDiffOn ℝ ∞ A W) (hB : ContDiffOn ℝ ∞ B W)

theorem admissible_open (hW : IsOpen W) : IsOpen (admissible P W) :=
  (first_smooth P).continuousOn.isOpen_inter_preimage (invertible_open P) hW

include hA in
theorem principal_smooth :
    ContDiffOn ℝ ∞ (principal P A) (admissible P W) :=
  (contDiffOn_clm_apply (𝕜 := ℝ) (E := Hess) (F := ℝ) (s := admissible P W)
    (f := principal P A)).mpr fun Q => by
    have ht : ContDiff ℝ ∞ (fun H => transform H Q) :=
      (contDiff_clm_apply_iff (𝕜 := ℝ) (E := Hess) (F := Hess) (f := transform)).mp
        transform_smooth Q
    have ha : ContDiffOn ℝ ∞ (A ∘ first P) (admissible P W) :=
      hA.comp ((first_smooth P).mono inter_subset_left) inter_subset_right
    exact ha.clm_apply (ht.comp_contDiffOn ((inverse_smooth P).mono inter_subset_left))

include hA hB in
theorem lower_smooth :
    ContDiffOn ℝ ∞ (lower P A B) (admissible P W) :=
  (hB.comp ((first_smooth P).mono inter_subset_left) inter_subset_right).sub
    ((principal_smooth P hA).clm_apply ((correction_smooth P).mono inter_subset_left))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E →L[ℝ] C(P.K,ℝ)) (J : E →L[ℝ] C(P.K,Slope)) (T : E →L[ℝ] Lp Hess 4 P.μ)

def data : Params E →L[ℝ] C(P.K,Raw) where
  toFun z := ⟨fun x => ((0,z.1.2),z.1.1 + V z.2 x,J z.2 x),by fun_prop⟩
  map_add' z w := by
    apply ContinuousMap.ext
    intro x
    simp [Prod.add_def,add_add_add_comm]
  map_smul' c z := by
    apply ContinuousMap.ext
    intro x
    simp [Prod.smul_mk,mul_add]
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun w : Params E × P.K =>
      (((0:X),w.1.1.2),w.1.1.1 + V w.1.2 w.2,J w.1.2 w.2))
    fun_prop

def raw (z : Params E) : C(P.K,Raw) :=
  ⟨fun x => ((x.val,z.1.2),z.1.1 + V z.2 x,J z.2 x),by fun_prop⟩

theorem raw_smooth : ContDiff ℝ ∞ (raw P V J) := by
  let c : C(P.K,Raw) := ⟨fun x => ((x.val,0),0,0),by fun_prop⟩
  have he : raw P V J = fun z => c + data P V J z := by
    funext z
    apply ContinuousMap.ext
    intro x
    change ((x.val,z.1.2),z.1.1 + V z.2 x,J z.2 x) =
      ((x.val,0),0,0) + (((0:X),z.1.2),z.1.1 + V z.2 x,J z.2 x)
    simp
  rw [he]
  exact contDiff_const.add (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Params E)
    (F := C(P.K,Raw)) (data P V J))

def domain (W : Set First) : Set (Params E) := raw P V J ⁻¹' valid P (admissible P W)

theorem domain_open (hW : IsOpen W) : IsOpen (domain P V J W) :=
  (valid_open P (admissible_open P hW)).preimage (raw_smooth P V J).continuous

theorem domain_iff (z : Params E) :
    z ∈ domain P V J W ↔ ∀ x : P.K, (P.linear z.1.2 x.val).IsInvertible ∧
      (P.move z.1.2 x.val,z.1.1 + V z.2 x,row P z.1.2 x.val (J z.2 x)) ∈ W := Iff.rfl

theorem base_mem {s₀ : ℝ} {u₀ : E}
    (hbase : ∀ x : P.K, (x.val,s₀+V u₀ x,J u₀ x) ∈ W) :
    ((s₀,0),u₀) ∈ domain P V J W := by
  rw [domain_iff]
  intro x
  simp only [P.linear_zero,P.move_zero,row_zero]
  exact ⟨⟨ContinuousLinearEquiv.refl ℝ X,rfl⟩,hbase x⟩

end Curvature.Graph.Heights.Conjugation
