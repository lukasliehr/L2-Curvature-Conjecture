import Curvature.Optical.MassiveShear.Differentiation.Equation
import Curvature.Sobolev.IntegerOrder
import Curvature.Sobolev.SmoothWeak

/-!
# The components of the split fields in the optical frame

For `st:a19-massive-shear:differentiation`. Over a patch the components of `U` in the optical frame
`E` are the weighted solution of the optical chart. All their derivatives in the plane variable are
bounded and square integrable, so they belong to every integer space `H^m`.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space)
open Differentiation (Weighted region dir)
open Heat.Parameter (Time)
open Massive (W₂)
open Sharp (X)
open Sharp.Frame (Word)
open Sobolev (directional HasL2Partials L2Class)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000

/-! ### Change of charts for the components of tensors -/

namespace Sheet

variable {S : ℝ} {G : Geometry S} {t : ℝ} {θ : Sphere} {C₁ C₂ : Sheet G t θ}

/-- The components of tensors in two charts of a cut are related by the matrix of the passage. -/
theorem pair_passage (m : Passage C₁.L C₂.L) (hm : ∀ z, C₂.κ (m.map z) = C₁.κ z) (z : X)
    {U : (ℝ × Space) [×2]→L[ℝ] ℝ} {V : (ℝ × Space) [×1]→L[ℝ] ℝ}
    (hU : AngularGeometry.pull (G.phase.proj (C₁.Φ z) θ) U = U)
    (hs : (G.phase.jet (C₁.Φ z) θ).stf U = U) :
    C₁.pair U V z = carry (m.R z) (C₂.pair U V (m.map z)) := by
  have hΦ : C₂.Φ (m.map z) = C₁.Φ z := Prod.ext rfl (hm z)
  have hE := passage_frame m hm z
  have hU' : AngularGeometry.pull (G.phase.proj (C₂.Φ (m.map z)) θ) U = U := by rwa [hΦ]
  have hs' : (G.phase.jet (C₂.Φ (m.map z)) θ).stf U = U := by rwa [hΦ]
  refine fibre_ext (fun i j => ?_) fun i => ?_
  · have h₁ (Y Y' : ℝ × Space) : U ![Y,Y'] = AngularGeometry.untwo U Y Y' :=
      (AngularGeometry.untwo_apply U Y Y').symm
    rw [C₁.pair_tensor z hU hs,(m.frameMatrix z).carry_tensor]
    simp only [C₂.pair_tensor (m.map z) hU' hs',h₁,hE,Fin.sum_univ_two,map_add,map_smul,add_apply,
      smul_apply,smul_eq_mul,Complex.real_smul]
    push_cast
    ring
  · have h₁ (Y : ℝ × Space) : V ![Y] = AngularGeometry.unone V Y :=
      (AngularGeometry.unone_apply V Y).symm
    rw [pair_covector,FrameMatrix.carry_covector]
    simp only [pair_covector,h₁,hE,Fin.sum_univ_two,map_add,map_smul,smul_eq_mul,
      Complex.real_smul]
    push_cast
    ring

/-- The components of a pair `(T₂,-iT₁)` in two charts of a cut. -/
theorem skew_passage (m : Passage C₁.L C₂.L) (hm : ∀ z, C₂.κ (m.map z) = C₁.κ z)
    {T₂ : ℝ × Space → (ℝ × Space) [×2]→L[ℝ] ℝ} {T₁ : ℝ × Space → (ℝ × Space) [×1]→L[ℝ] ℝ}
    (hU : ∀ z, AngularGeometry.pull (G.phase.proj (C₁.Φ z) θ) (T₂ (C₁.Φ z)) = T₂ (C₁.Φ z))
    (hs : ∀ z, (G.phase.jet (C₁.Φ z) θ).stf (T₂ (C₁.Φ z)) = T₂ (C₁.Φ z)) :
    C₁.skew T₂ T₁ = m.pull (C₂.skew T₂ T₁) := by
  funext z
  have hΦ : C₂.Φ (m.map z) = C₁.Φ z := Prod.ext rfl (hm z)
  have h₀ : (G.phase.jet (C₁.Φ z) θ).stf (0 : (ℝ × Space) [×2]→L[ℝ] ℝ) = 0 := by
    simpa using AngularGeometry.Jet.stf_sub (j := G.phase.jet (C₁.Φ z) θ) 0 0
  change C₁.pair (T₂ (C₁.Φ z)) 0 z - Complex.I • C₁.pair 0 (T₁ (C₁.Φ z)) z =
    carry (m.R z) (C₂.pair (T₂ (C₂.Φ (m.map z))) 0 (m.map z) -
      Complex.I • C₂.pair 0 (T₁ (C₂.Φ (m.map z))) (m.map z))
  rw [hΦ,(m.frameMatrix z).carry_sub,(m.frameMatrix z).carry_smul,pair_passage m hm z (hU z) (hs z),
    pair_passage m hm z (V := T₁ (C₁.Φ z)) (by ext k; rfl) h₀]

end Sheet

/-! ### Derivatives of weighted sections -/

section Components

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    {D : Prepared K T prof S h η} {U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
    {Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ} (H : D.Split U Z) (P : Patch) (t : Time S)
    (v : ℝ) {V : ℝ} {u : (ℝ × X) × X → C(Icc 0 S,W₂)}

/-- Directional derivatives of weighted sections in the plane variable. -/
theorem weighted_directional {O : Set (ℝ × X)} (h : Weighted O u) (hO : IsOpen O) (vs : List X) :
    ∃ u' : (ℝ × X) × X → C(Icc 0 S,W₂), Weighted O u' ∧ ∀ q ∈ O, ∀ t,
      directional vs (fun y => u (q,y) t) = fun y => u' (q,y) t := by
  induction vs with
  | nil => exact ⟨u,h,fun _ _ _ => rfl⟩
  | cons w vs ih =>
    obtain ⟨u',h',he⟩ := ih
    refine ⟨dir (0,w) u',h'.dir hO _,fun q hq t => funext fun y => ?_⟩
    change fderiv ℝ (directional vs fun y => u (q,y) t) y w = _
    rw [he q hq t]
    have h₁ : HasFDerivAt u' (fderiv ℝ u' (q,y)) (q,y) :=
      ((h'.smooth.contDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hq,mem_univ y⟩)).differentiableAt
        (by simp)).hasFDerivAt
    have h₂ := (ContinuousMap.evalCLM ℝ t).hasFDerivAt.comp y
      (h₁.comp y (hasFDerivAt_prodMk_right q y))
    exact DFunLike.congr_fun h₂.fderiv w

/-- Weighted sections belong to every integer Sobolev space of the plane. -/
theorem weighted_integer {O : Set (ℝ × X)} (h : Weighted O u) (hO : IsOpen O) {q : ℝ × X}
    (hq : q ∈ O) (t : Icc 0 S) (m : ℕ) :
    HasL2Partials m ((weighted_memLp h hq t).toLp fun y => u (q,y) t) := fun α _ => by
  obtain ⟨u',h',he⟩ := weighted_directional h hO (Sobolev.coordinateDirections α)
  have h₁ := weighted_memLp h' hq t
  have h₂ := (Sobolev.classical_weak (U := ⊤) ((weighted_slice h hq t).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl (∑ i, α i))).contDiffOn α le_rfl).1
  rw [he q hq t] at h₂
  exact ⟨h₁.toLp _,h₂.congr (ae_restrict_of_ae (weighted_memLp h hq t).coeFn_toLp.symm)
    (ae_restrict_of_ae h₁.coeFn_toLp.symm)⟩

include H

/-- The components of `U` in the optical frame are the solution of the optical chart. -/
theorem Prepared.Split.optical_eq {ϑ : X} (hu : Weighted (region (D.box P.toWindow) V) u)
    (he : ∀ (t : Icc 0 S) v ϑ (hϑ : ϑ ∈ P.W), |v| < V → ϑ ∈ interior P.K → ∀ y,
      shifted (D.exterior.plane P D.coordinates t.2 v hϑ) (fun y => u ((v,ϑ),y) t) y =
        D.labels P (D.sourceA P) (t,(v,y),ϑ)) (hv : |v| < V) (hk : ϑ ∈ interior P.K)
    (hϑ : ϑ ∈ P.W) : (D.exterior.sheet P D.coordinates t.property v hϑ).skew
      (fun p => U p (P.ang ϑ)) (fun p => Z p (P.ang ϑ)) = fun y => u ((v,ϑ),y) t := by
  let C₁ := D.sheet v (P.ang ϑ) t
  let C₂ := D.exterior.sheet P D.coordinates t.property v hϑ
  let m : Passage C₁.L C₂.L := D.passage v t P hϑ
  have h₁ : C₁.skew (fun p => U p (P.ang ϑ)) (fun p => Z p (P.ang ϑ)) =
      m.pull (C₂.skew (fun p => U p (P.ang ϑ)) fun p => Z p (P.ang ϑ)) :=
    Sheet.skew_passage m (D.change_point v t P)
      (fun z => H.screen₂ (C₁.Φ z) t.property (P.ang ϑ))
      (fun z => H.traceFree (C₁.Φ z) t.property (P.ang ϑ))
  have h₂ : C₁.skew (fun p => U p (P.ang ϑ)) (fun p => Z p (P.ang ϑ)) =
      fun y => D.components v (P.ang ϑ) U Z (t.val,y) := funext fun y =>
    (congrArg₂ (fun a b => a - Complex.I • b)
      (D.face_pair v (P.ang ϑ) t (fun p => U p (P.ang ϑ)) 0 y)
      (D.face_pair v (P.ang ϑ) t 0 (fun p => Z p (P.ang ϑ)) y)).symm
  have h₃ := (H.represents v (P.ang ϑ) t).unique (D.represents_chart v t P hϑ hu he hv hk)
  have h₄ : m.pull (C₂.skew (fun p => U p (P.ang ϑ)) fun p => Z p (P.ang ϑ)) =
      m.pull fun y => u ((v,ϑ),y) t := h₁.symm.trans (h₂.trans h₃)
  have h₅ := congrArg m.symm.pull h₄
  rw [m.symm_pull,m.symm_pull] at h₅
  exact h₅

/-- The components of `U` in the optical frame of a patch are smooth, bounded and belong on each cut
to every integer Sobolev space. -/
theorem Prepared.Split.optical_components {ϑ : X} (hϑ : ϑ ∈ P.W) :
    let w : X → W₂ := (D.exterior.sheet P D.coordinates t.property v hϑ).skew
      (fun p => U p (P.ang ϑ)) fun p => Z p (P.ang ϑ)
    ContDiff ℝ ∞ w ∧ (∃ C : ℝ, ∀ y, ‖w y‖ ≤ C) ∧ ∃ f : L2Class 2 W₂, f =ᵐ[volume] w ∧
      ∀ m : ℕ, f ∈ range (Sobolev.Hs.physical (d := 2) (E := W₂) (Nat.cast_nonneg m)) := by
  have h (P : Patch) (hϑ : ϑ ∈ P.W) (hk : ϑ ∈ interior P.K) :
      let w : X → W₂ := (D.exterior.sheet P D.coordinates t.property v hϑ).skew
        (fun p => U p (P.ang ϑ)) fun p => Z p (P.ang ϑ)
      ContDiff ℝ ∞ w ∧ (∃ C : ℝ, ∀ y, ‖w y‖ ≤ C) ∧ ∃ f : L2Class 2 W₂, f =ᵐ[volume] w ∧
        ∀ m : ℕ, f ∈ range (Sobolev.Hs.physical (d := 2) (E := W₂) (Nat.cast_nonneg m)) := by
    obtain ⟨u,hu,he⟩ := D.chartSolution P (|v|+1)
    have hv : |v| < |v|+1 := lt_add_one _
    have hq : (v,ϑ) ∈ region (D.box P.toWindow) (|v|+1) := ⟨hv,hk⟩
    have hO : IsOpen (region (D.box P.toWindow) (|v|+1)) := Differentiation.region_open _ _
    rw [H.optical_eq P t v hu he hv hk hϑ]
    obtain ⟨C,hC⟩ := hu.bounds hq
    refine ⟨weighted_slice hu hq t,⟨C,fun y => ?_⟩,(weighted_memLp hu hq t).toLp _,
      (weighted_memLp hu hq t).coeFn_toLp,fun m =>
        (Sobolev.Hs.mem_integer_iff m _).mpr (weighted_integer hu hO hq t m)⟩
    exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_weight y)).trans ((hC t).2.2 y)
  obtain ⟨K',hK',hk,hs⟩ := exists_compact_subset P.isOpen hϑ
  exact h ⟨⟨P.W,K',P.isOpen,hK',hs⟩,P.ψ,P.atlas,P.O,P.a,P.frame,P.inside⟩ hϑ hk

end Components

end Curvature.Optical.MassiveShear
