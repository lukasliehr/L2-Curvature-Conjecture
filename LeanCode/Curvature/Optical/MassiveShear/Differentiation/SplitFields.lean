import Curvature.Optical.MassiveShear.Differentiation.FrameTensor
import Curvature.Optical.MassiveShear.Differentiation.Reality
import Curvature.Optical.MassiveShear.Localized

/-!
# The fields `X` and `iV` on the slab

For `st:a19-massive-shear:differentiation`. Every cut has a smooth representative of
`U = (D+i)^{-1}F_τ = (X,V)`, and its components `X`, `iV` in the parallel frame are real. They
define screen tensors on the slab, which are the split fields.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology ComplexConjugate
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space)
open Differentiation (region Weighted)
open Heat.Parameter (Time)
open Massive (W₂ block₂)
open Sharp (X)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000

theorem mirror_norm (c : W₂) : ‖mirror c‖ = ‖c‖ := by
  have h₁ : ‖(mirror c).ofLp.1‖ = ‖c.ofLp.1‖ := by
    change ‖(mirror c).ofLp.1.val‖ = ‖c.ofLp.1.val‖
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun w _ => ?_)
    have hw : w = ![w 0,w 1] := by funext a; fin_cases a <;> rfl
    rw [hw,mirror_tensor,Complex.norm_conj]
  have h₂ : ‖(mirror c).ofLp.2‖ = ‖c.ofLp.2‖ := by
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
    rw [mirror_covector,norm_neg,Complex.norm_conj]
  rw [WithLp.prod_norm_eq_of_L2,WithLp.prod_norm_eq_of_L2]
  exact congrArg₂ (fun a b : ℝ => √(a^2 + b^2)) h₁ h₂

namespace Sheet

variable {S : ℝ} {G : Geometry S} {t : ℝ} {θ : Sphere} {C₁ C₂ : Sheet G t θ}

/-- The frames of two charts are related by the matrix of the passage. -/
theorem passage_frame (m : Passage C₁.L C₂.L) (hm : ∀ z, C₂.κ (m.map z) = C₁.κ z) (z : X)
    (j : Fin 2) : C₁.E z j = ∑ a, m.R z a j • C₂.E (m.map z) a := by
  have h₁ : C₁.κ = C₂.κ ∘ m.map := funext fun z => (hm z).symm
  have h₂ := fderiv_comp z ((C₂.smooth.differentiable (by simp)) (m.map z))
    ((m.smooth.differentiable (by simp)) z)
  change C₁.lift z (C₁.L.e z j) = ∑ a, m.R z a j • C₂.lift (m.map z) (C₂.L.e (m.map z) a)
  rw [Sheet.lift_apply,h₁,h₂,ContinuousLinearMap.comp_apply,m.frame z j,map_sum]
  simp only [Fin.sum_univ_two,map_smul,Sheet.lift_apply]
  refine Prod.ext ?_ ?_
  · simp
  · rfl

end Sheet

namespace Prepared

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) (v : ℝ) (θ : Sphere) (t : Time S)

/-- Every cut has a smooth representative of `U`, which solves the shifted equation. -/
theorem exists_smooth_represents : ∃ w : X → W₂, ContDiff ℝ ∞ w ∧
    MemLp w 2 (D.cut v θ t).area ∧
      (∀ y, shifted (D.cut v θ t) w y = D.source v θ (t.val,y)) ∧ D.Represents v θ t w := by
  have h (P : Patch) (ϑ : X) (hk : ϑ ∈ interior P.K) : ∃ w : X → W₂, ContDiff ℝ ∞ w ∧
      MemLp w 2 (D.cut v (P.ang ϑ) t).area ∧
        (∀ y, shifted (D.cut v (P.ang ϑ) t) w y = D.source v (P.ang ϑ) (t.val,y)) ∧
          D.Represents v (P.ang ϑ) t w := by
    obtain ⟨u,hu,he⟩ := D.chartSolution P (|v|+1)
    obtain ⟨c,hc⟩ := D.pinned P
    have hv : |v| < |v|+1 := lt_add_one _
    have hϑ : ϑ ∈ P.W := P.subset (interior_subset hk)
    have hq : (v,ϑ) ∈ region (D.box P.toWindow) (|v|+1) := ⟨hv,hk⟩
    have h₁ := weighted_slice hu hq t
    have h₂ := weighted_memLp hu hq t
    refine ⟨_,(D.passage v t P hϑ).pull_smooth h₁,
      (D.passage v t P hϑ).pull_memLp h₁ ((hc t v ϑ hϑ).memLp h₂),fun y => ?_,
      D.represents_chart v t P hϑ hu he hv hk⟩
    rw [(D.passage v t P hϑ).shifted_pull h₁,funext (he t v ϑ hϑ hv hk)]
    exact congrFun (D.pull_optical_source v t P hϑ) y
  obtain ⟨P,hθ,hK⟩ := Patch.exists θ
  have h₁ : P.ang (P.ψ θ) = θ := P.ψ.left_inv hθ
  have h₂ := h P (P.ψ θ) (mem_interior_iff_mem_nhds.mpr hK)
  rwa [h₁] at h₂

/-- The smooth representative of `U` in the parallel frame. -/
def cutRep : X → W₂ := (D.exists_smooth_represents v θ t).choose

theorem cutRep_smooth : ContDiff ℝ ∞ (D.cutRep v θ t) :=
  (D.exists_smooth_represents v θ t).choose_spec.1

theorem cutRep_memLp : MemLp (D.cutRep v θ t) 2 (D.cut v θ t).area :=
  (D.exists_smooth_represents v θ t).choose_spec.2.1

theorem cutRep_equation (y : X) :
    shifted (D.cut v θ t) (D.cutRep v θ t) y = D.source v θ (t.val,y) :=
  (D.exists_smooth_represents v θ t).choose_spec.2.2.1 y

theorem cutRep_represents : D.Represents v θ t (D.cutRep v θ t) :=
  (D.exists_smooth_represents v θ t).choose_spec.2.2.2

theorem mirror_source (y : X) :
    mirror (D.source v θ (t.val,y)) = -D.source v θ (t.val,y) := by
  rw [D.source_sheet v t θ y]
  refine fibre_ext (fun i j => ?_) fun i => ?_
  · rw [mirror_tensor]
    change conj (0:ℂ) = -0
    rw [map_zero,neg_zero]
  · rw [mirror_covector]
    exact congrArg Neg.neg (Complex.conj_ofReal _)

/-- The fields `X` and `iV` are real. -/
theorem cutRep_real (y : X) : mirror (D.cutRep v θ t y) = D.cutRep v θ t y := by
  have h₁ : D.Represents v θ t fun y => mirror (D.cutRep v θ t y) := by
    refine D.represents_of_smooth v θ t (mirror_smooth (D.cutRep_smooth v θ t))
      ((D.cutRep_memLp v θ t).congr_norm
        (mirror_smooth (D.cutRep_smooth v θ t)).continuous.aestronglyMeasurable
          (.of_forall fun y => (mirror_norm _).symm)) (D.source_memLp v θ t) fun y => ?_
    rw [shifted_mirror _ (D.cutRep_smooth v θ t),D.cutRep_equation v θ t,D.mirror_source,neg_neg]
  exact congrFun (h₁.unique (D.cutRep_represents v θ t)) y

/-- The pair of tensors with the components of `X` and `iV` at a point of a face. -/
def faceValue (y : X) : ((ℝ × Space) [×2]→L[ℝ] ℝ) × ((ℝ × Space) [×1]→L[ℝ] ℝ) :=
  (frameTwo (D.slab.metric ((D.face v θ).Φ (t.val,y))) ((D.face v θ).E (t.val,y))
      (D.cutRep v θ t y),
    frameOne (D.slab.metric ((D.face v θ).Φ (t.val,y))) ((D.face v θ).E (t.val,y))
      (D.cutRep v θ t y))

variable {v θ t} in
theorem label_unique {v' : ℝ} {t' : Time S} {y y' : X}
    (h : (D.face v' θ).Φ (t'.val,y') = (D.face v θ).Φ (t.val,y)) : v' = v ∧ t' = t ∧ y' = y := by
  have hz : (t.val,y) ∈ ClosedData.cylinder 0 S X := ClosedData.mem (p := (t.val,y)) t.property
  have hz' : (t'.val,y') ∈ ClosedData.cylinder 0 S X :=
    ClosedData.mem (p := (t'.val,y')) t'.property
  have h₁ : v' = v := by
    rw [← (D.face v θ).level hz,← (D.face v' θ).level hz',h]
  subst h₁
  have h₂ := (D.face v' θ).bijective.injOn hz' hz h
  exact ⟨rfl,Subtype.ext (congrArg Prod.fst h₂),congrArg Prod.snd h₂⟩

open scoped Classical in
/-- The pair `(X,iV)` on the slab. -/
def splitValue (p : ℝ × Space) (θ : Sphere) :
    ((ℝ × Space) [×2]→L[ℝ] ℝ) × ((ℝ × Space) [×1]→L[ℝ] ℝ) :=
  if h : ∃ (w : ℝ × Time S × X), (D.face w.1 θ).Φ (w.2.1.val,w.2.2) = p then
    D.faceValue h.choose.1 θ h.choose.2.1 h.choose.2.2 else 0

/-- The value does not depend on the choices. -/
theorem splitValue_face (y : X) :
    D.splitValue ((D.face v θ).Φ (t.val,y)) θ = D.faceValue v θ t y := by
  have h : ∃ (w : ℝ × Time S × X), (D.face w.1 θ).Φ (w.2.1.val,w.2.2) =
      (D.face v θ).Φ (t.val,y) := ⟨(v,t,y),rfl⟩
  rw [splitValue,dif_pos h]
  obtain ⟨h₁,h₂,h₃⟩ := D.label_unique h.choose_spec
  rw [h₁,h₂,h₃]

/-- The field `X`. -/
def splitX (p : ℝ × Space) (θ : Sphere) : (ℝ × Space) [×2]→L[ℝ] ℝ := (D.splitValue p θ).1

/-- The field `Z = iV`. -/
def splitZ (p : ℝ × Space) (θ : Sphere) : (ℝ × Space) [×1]→L[ℝ] ℝ := (D.splitValue p θ).2

theorem splitX_face (y : X) : D.splitX ((D.face v θ).Φ (t.val,y)) θ =
    frameTwo (D.slab.metric ((D.face v θ).Φ (t.val,y))) ((D.face v θ).E (t.val,y))
      (D.cutRep v θ t y) := congrArg Prod.fst (D.splitValue_face v θ t y)

theorem splitZ_face (y : X) : D.splitZ ((D.face v θ).Φ (t.val,y)) θ =
    frameOne (D.slab.metric ((D.face v θ).Φ (t.val,y))) ((D.face v θ).E (t.val,y))
      (D.cutRep v θ t y) := congrArg Prod.snd (D.splitValue_face v θ t y)

/-- A property of the points of the slab may be checked in the charts of the faces. -/
theorem of_label {motive : ℝ × Space → Sphere → Prop}
    (h : ∀ v θ (t : Time S) y, motive ((D.face v θ).Φ (t.val,y)) θ) {p : ℝ × Space}
    (hp : p.1 ∈ Icc 0 S) (θ : Sphere) : motive p θ := by
  obtain ⟨y,hy⟩ := D.exists_label hp θ
  have h₁ := h (D.phase.u (p.1,p.2,θ)) θ ⟨p.1,hp⟩ y
  rwa [hy] at h₁

/-- The components of the fields are the representative of `U`. -/
theorem components_split (y : X) :
    D.components v θ D.splitX D.splitZ (t.val,y) = D.cutRep v θ t y := by
  have hz : (t.val,y) ∈ ClosedData.cylinder 0 S X := ClosedData.mem (p := (t.val,y)) t.property
  have hs := (D.face v θ).screenPair hz
  obtain ⟨h₁,h₂⟩ := mirror_fixed (D.cutRep_real v θ t y)
  refine fibre_ext (fun i j => ?_) fun i => ?_
  · have h₀ : ((D.face v θ).tensorPart 0 (t.val,y)).val ![i,j] = 0 := by
      change Massive.stfProject ℂ (WithLp.toLp 2 fun w =>
        ((D.face v θ).comp 0 (t.val,y) w : ℂ)) ![i,j] = 0
      rw [Massive.stfProject_apply]
      simp [Face.comp_apply]
    have h₃ := (D.face v θ).tensorPart_apply hz (U := fun p => D.splitX p θ)
      (by
        rw [D.splitX_face v θ t y]
        exact frameTwo_screen hz.1 (mem_univ θ) hs _)
      (by
        rw [D.splitX_face v θ t y]
        exact frameTwo_stf hz.1 (mem_univ θ) hs _) i j
    change ((D.face v θ).tensorPart (fun p => D.splitX p θ) (t.val,y)).val ![i,j] -
      Complex.I * ((D.face v θ).tensorPart 0 (t.val,y)).val ![i,j] = _
    rw [h₀,mul_zero,sub_zero,h₃]
    dsimp only
    rw [D.splitX_face v θ t y,frameTwo_pair hs]
    exact h₁ i j
  · rw [components_snd (D := D) (U := D.splitX) (Z := D.splitZ) i,D.splitZ_face v θ t y,
      frameOne_pair hs]
    exact h₂ i

/-- The fields `X` and `iV` are the split fields. -/
theorem split : D.Split D.splitX D.splitZ where
  screen₂ p hp θ := D.of_label (motive := fun p θ => AngularGeometry.pull (D.phase.proj p θ)
    (D.splitX p θ) = D.splitX p θ) (fun v θ t y => by
      have hz : (t.val,y) ∈ ClosedData.cylinder 0 S X :=
        ClosedData.mem (p := (t.val,y)) t.property
      rw [D.splitX_face v θ t y]
      exact frameTwo_screen hz.1 (mem_univ θ) ((D.face v θ).screenPair hz) _) hp θ
  screen₁ p hp θ := D.of_label (motive := fun p θ => AngularGeometry.pull (D.phase.proj p θ)
    (D.splitZ p θ) = D.splitZ p θ) (fun v θ t y => by
      have hz : (t.val,y) ∈ ClosedData.cylinder 0 S X :=
        ClosedData.mem (p := (t.val,y)) t.property
      rw [D.splitZ_face v θ t y]
      exact frameOne_screen hz.1 (mem_univ θ) ((D.face v θ).screenPair hz) _) hp θ
  traceFree p hp θ := D.of_label (motive := fun p θ => (D.phase.jet p θ).stf
    (D.splitX p θ) = D.splitX p θ) (fun v θ t y => by
      have hz : (t.val,y) ∈ ClosedData.cylinder 0 S X :=
        ClosedData.mem (p := (t.val,y)) t.property
      rw [D.splitX_face v θ t y]
      exact frameTwo_stf hz.1 (mem_univ θ) ((D.face v θ).screenPair hz) _) hp θ
  represents v θ t := by
    rw [funext (D.components_split v θ t)]
    exact D.cutRep_represents v θ t

end Prepared

end Curvature.Optical.MassiveShear
