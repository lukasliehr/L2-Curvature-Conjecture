import Curvature.Optical.MassiveShear.Differentiation.Regular
import Curvature.Optical.MassiveShear.Differentiation.SplitFields

/-!
# The split fields over a patch of angles

For `st:a19-massive-shear:differentiation`. Over a patch the fields `X` and `iV` have the components
of the chart solution in the optical frame, at the optical coordinates of the point. The chart
solution is a smooth map into paths and the coefficients are smooth up to the caps. Hence the fields
have jointly continuous derivatives of all orders in space and angle.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space)
open AngularGeometry (one two)
open Differentiation (Reg Sliced region Weighted sliced_prod)
open Heat.Parameter (Time)
open Massive (W₂)
open Sharp (X)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000

/-- The real component `Re X_{ab}`. -/
def partTwo (a b : Fin 2) : W₂ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun c => (c.ofLp.1.val ![a,b]).re
      map_add' := fun _ _ => rfl
      map_smul' := fun r c => by
        change ((r : ℝ) • c.ofLp.1.val ![a,b]).re = r * (c.ofLp.1.val ![a,b]).re
        rw [Complex.smul_re,smul_eq_mul] } 1 fun c => by
    rw [one_mul]
    exact (Complex.abs_re_le_norm _).trans ((EuclideanSpace.norm_eq c.ofLp.1.val ▸
      Real.abs_le_sqrt (Finset.single_le_sum (f := fun w => ‖c.ofLp.1.val w‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ ![a,b])) |>.trans' (le_abs_self _)).trans
          (WithLp.norm_fst_le _ c))

/-- The real component `Re iV_a`. -/
def partOne (a : Fin 2) : W₂ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun c => (Complex.I * c.ofLp.2 a).re
      map_add' := fun c c' => by
        change (Complex.I * (c.ofLp.2 a + c'.ofLp.2 a)).re = _
        rw [mul_add,Complex.add_re]
      map_smul' := fun r c => by
        change (Complex.I * ((r : ℝ) • c.ofLp.2 a)).re = r * (Complex.I * c.ofLp.2 a).re
        rw [mul_smul_comm,Complex.smul_re,smul_eq_mul] } 1 fun c => by
    rw [one_mul]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,Complex.norm_I,one_mul]
    exact (PiLp.norm_apply_le c.ofLp.2 a).trans (WithLp.norm_snd_le _ c)

/-- Products of covectors and vectors. -/
theorem Differentiation.Reg.smulRight {E V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set (ℝ × E)} {n : ℕ} {ξ : ℝ × E → V →L[ℝ] ℝ} {f : ℝ × E → W} (hξ : Reg U n ξ)
    (hU : Sliced U) (hf : Reg U n f) : Reg U n fun z => (ξ z).smulRight (f z) :=
  hξ.bilinear hU (ContinuousLinearMap.smulRightL ℝ V W) hf

section Tensors

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {U : Set (ℝ × E)} (hU : Sliced U) {n : ℕ} {ξ : Fin 2 → ℝ × E → V →L[ℝ] ℝ}
    (hξ : ∀ a, Reg U n (ξ a))
include hU hξ

theorem reg_frameTwo {c : Fin 2 → Fin 2 → ℝ × E → ℝ} (hc : ∀ a b, Reg U n (c a b)) :
    Reg U n fun z => ∑ a, ∑ b, c a b z • two ((ξ a z).smulRight (ξ b z)) :=
  .sum hU _ fun a _ => .sum hU _ fun b _ => by
    have h₁ : Reg U n fun z => (ξ a z).smulRight (ξ b z) := (hξ a).smulRight hU (hξ b)
    have h₂ : Reg U n fun z => two ((ξ a z).smulRight (ξ b z)) := h₁.post hU two
    exact (hc a b).bilinear hU (ContinuousLinearMap.lsmul ℝ ℝ) h₂

theorem reg_frameOne {c : Fin 2 → ℝ × E → ℝ} (hc : ∀ a, Reg U n (c a)) :
    Reg U n fun z => ∑ a, c a z • one (ξ a z) :=
  .sum hU _ fun a _ => by
    have h₁ : Reg U n fun z => one (ξ a z) := (hξ a).post hU one
    exact (hc a).bilinear hU (ContinuousLinearMap.lsmul ℝ ℝ) h₁

end Tensors

namespace Geometry

variable {S : ℝ} (G : Geometry S) (P : Patch)

/-- The covector `g(E_a,·)` of a frame vector on the slab. -/
def dualA (a : Fin 2) (z : ℝ × Space × X) : (ℝ × Space) →L[ℝ] ℝ :=
  (G.metricA z (G.screenA P a z)).comp (.snd ℝ ℝ Space)

theorem dualA_eq (a : Fin 2) (z : ℝ × Space × X) :
    G.slab.metric (z.1,z.2.1) (0,G.screenA P a z) = G.dualA P a z := by
  refine ContinuousLinearMap.ext fun w => ?_
  rw [G.slab.metric_apply]
  change -(G.slab.n (z.1,z.2.1))^2 * 0 * w.1 + G.slab.slice (z.1,z.2.1) (G.screenA P a z) w.2 = _
  rw [mul_zero,zero_mul,zero_add]
  rfl

theorem Exterior.dualA_smooth (h : G.Exterior) (hc : G.Coordinates) (a : Fin 2) :
    ContDiffOn ℝ ∞ (G.dualA P a) (G.box P.toWindow).dom :=
  (((h.metric_zero P.toWindow).smooth.clm_apply (h.screenA_zero P hc a).smooth)).clm_comp
    contDiffOn_const

end Geometry

namespace Prepared

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) (P : Patch) (t : Time S)

theorem optical_frame {v : ℝ} {ϑ : X} (hϑ : ϑ ∈ P.W) (y : X) (a : Fin 2) :
    (D.exterior.sheet P D.coordinates t.property v hϑ).E y a =
      (0,D.screenA P a (t.val,D.invA P (t.val,(v,y),ϑ),ϑ)) := by
  have h₁ := ((D.optical_coefficients P D.exterior D.coordinates
    (D := Massive.block₂)).columns t t.property v ϑ hϑ y).fderiv
  change ((0,fderiv ℝ (fun y => D.invA P (t.val,(v,y),ϑ)) y
    ((D.exterior.plane P D.coordinates t.property v hϑ).e y a)) : ℝ × Space) = _
  rw [h₁,D.exterior.plane_e P D.coordinates t.property v hϑ y a]
  rfl

variable {V : ℝ} {u : (ℝ × X) × X → C(Icc 0 S,W₂)}

/-- The fields in the optical frame over a patch. -/
theorem split_patch (hu : Weighted (region (D.box P.toWindow) V) u)
    (he : ∀ (t : Icc 0 S) v ϑ (hϑ : ϑ ∈ P.W), |v| < V → ϑ ∈ interior P.K → ∀ y,
      shifted (D.exterior.plane P D.coordinates t.2 v hϑ) (fun y => u ((v,ϑ),y) t) y =
        D.labels P (D.sourceA P) (t,(v,y),ϑ)) {x : Space} {ϑ : X} (hk : ϑ ∈ interior P.K)
    (hv : |D.phaseA P (t.val,x,ϑ)| < V) :
    D.splitX (t.val,x) (P.ang ϑ) = frameTwo (D.slab.metric (t.val,x))
        (fun a => (0,D.screenA P a (t.val,x,ϑ)))
        (u ((D.phaseA P (t.val,x,ϑ),ϑ),(D.mapA P (t.val,x,ϑ)).2) t) ∧
      D.splitZ (t.val,x) (P.ang ϑ) = frameOne (D.slab.metric (t.val,x))
        (fun a => (0,D.screenA P a (t.val,x,ϑ)))
        (u ((D.phaseA P (t.val,x,ϑ),ϑ),(D.mapA P (t.val,x,ϑ)).2) t) := by
  have hϑ : ϑ ∈ P.W := P.subset (interior_subset hk)
  obtain ⟨y,hy⟩ := D.exists_label (p := (t.val,x)) t.property (P.ang ϑ)
  change (D.face (D.phaseA P (t.val,x,ϑ)) (P.ang ϑ)).Φ (t.val,y) = (t.val,x) at hy
  generalize D.phaseA P (t.val,x,ϑ) = v at hy hv ⊢
  let m := D.passage v t P hϑ
  have hx : (D.face v (P.ang ϑ)).x (t.val,y) = x := congrArg Prod.snd hy
  have h₁ : m.map y = (D.mapA P (t.val,x,ϑ)).2 := by
    change (D.mapA P (t.val,(D.face v (P.ang ϑ)).x (t.val,y),ϑ)).2 = _
    rw [hx]
  have h₂ : D.cutRep v (P.ang ϑ) t y =
      carry (m.R y) (u ((v,ϑ),(D.mapA P (t.val,x,ϑ)).2) t) := by
    rw [← h₁]
    exact congrFun ((D.cutRep_represents v (P.ang ϑ) t).unique
      (D.represents_chart v t P hϑ hu he hv hk)) y
  have h₃ (j : Fin 2) : (D.face v (P.ang ϑ)).E (t.val,y) j =
      ∑ a, m.R y a j • ((0,D.screenA P a (t.val,x,ϑ)) : ℝ × Space) := by
    rw [← D.sheet_E,Sheet.passage_frame (C₁ := D.sheet v (P.ang ϑ) t)
      (C₂ := D.exterior.sheet P D.coordinates t.property v hϑ) m (D.change_point v t P) y j]
    refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
    rw [D.optical_frame P t hϑ]
    have h₄ : D.invA P (t.val,(v,m.map y),ϑ) = x := (D.change_point v t P y).trans hx
    rw [h₄]
  have h₅ := D.splitX_face v (P.ang ϑ) t y
  have h₆ := D.splitZ_face v (P.ang ϑ) t y
  rw [hy,h₂] at h₅ h₆
  exact ⟨h₅.trans (frameTwo_carry _ (m.frameMatrix y) h₃ _),
    h₆.trans (frameOne_carry _ (m.frameMatrix y) h₃ _)⟩

/-- The part of the slab over a patch with bounded phase. -/
def patchRegion (V : ℝ) : Set (ℝ × Space × X) :=
  {z | z ∈ Icc 0 S ×ˢ ((univ : Set Space) ×ˢ interior P.K) ∧ |D.phaseA P z| < V}

theorem patchRegion_dom {z : ℝ × Space × X} (hz : z ∈ D.patchRegion P V) :
    z ∈ (D.box P.toWindow).dom := ⟨hz.1.1,mem_univ _,P.subset (interior_subset hz.1.2.2)⟩

theorem patchRegion_sliced : Sliced (D.patchRegion P V) := by
  intro z hz
  have h₁ : ContinuousAt (fun q => |D.phaseA P (z.1,q)|) z.2 :=
    (Symbol.at_time (D.phaseA_smooth P) hz.1.1 z.2.1 (P.subset
      (interior_subset hz.1.2.2))).continuousAt.abs
  filter_upwards [h₁.eventually_lt continuousAt_const hz.2,
    (isOpen_univ.prod isOpen_interior).mem_nhds hz.1.2] with q h₂ h₃
  exact ⟨⟨hz.1.1,h₃⟩,h₂⟩

/-- The components of the fields have all spatial and angular derivatives. -/
theorem component_reg (hu : Weighted (region (D.box P.toWindow) V) u) (n : ℕ) :
    Reg (D.patchRegion P V) n fun z =>
      u ((D.phaseA P z,z.2.2),(D.mapA P z).2) (projIcc 0 S D.pos.le z.1) := by
  have hU := D.patchRegion_sliced P (V := V)
  have hs : D.patchRegion P V ⊆ (D.box P.toWindow).dom := fun z hz => D.patchRegion_dom P hz
  have hr {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × Space × X → F}
      (hf : ContDiffOn ℝ ∞ f (D.box P.toWindow).dom) : Reg (D.patchRegion P V) n f :=
    (Reg.of_smooth (uniqueDiffOn_Icc D.pos) (isOpen_univ.prod P.isOpen) hf).subset hs
  have h₁ := Reg.of_paths (n := n) D.pos.le
    ((Differentiation.region_open (D.box P.toWindow) V).prod isOpen_univ) hu.smooth
  have h₂ : ContDiffOn ℝ ∞ (fun z : ℝ × Space × X => ((D.phaseA P z,z.2.2),(D.mapA P z).2))
      (D.box P.toWindow).dom :=
    ((D.phaseA_smooth P).prodMk (contDiff_snd.comp contDiff_snd).contDiffOn).prodMk
      (contDiff_snd.comp_contDiffOn (D.exterior.mapA P).smooth)
  exact h₁.substitute hU (hr h₂) fun z hz => ⟨hz.1.1,⟨hz.2,hz.1.2.2⟩,mem_univ _⟩

/-- Over a patch the fields have all spatial and angular derivatives. -/
theorem split_reg (n : ℕ) :
    Reg (Icc 0 S ×ˢ ((univ : Set Space) ×ˢ interior P.K)) n
        (fun z => D.splitX (z.1,z.2.1) (P.ang z.2.2)) ∧
      Reg (Icc 0 S ×ˢ ((univ : Set Space) ×ˢ interior P.K)) n
        (fun z => D.splitZ (z.1,z.2.1) (P.ang z.2.2)) := by
  have h (V : ℝ) : Reg (D.patchRegion P V) n (fun z => D.splitX (z.1,z.2.1) (P.ang z.2.2)) ∧
      Reg (D.patchRegion P V) n (fun z => D.splitZ (z.1,z.2.1) (P.ang z.2.2)) := by
    obtain ⟨u,hu,he⟩ := D.chartSolution P V
    have hU := D.patchRegion_sliced P (V := V)
    have hc := D.component_reg P hu n
    have hd (a : Fin 2) : Reg (D.patchRegion P V) n (D.dualA P a) :=
      (Reg.of_smooth (uniqueDiffOn_Icc D.pos) (isOpen_univ.prod P.isOpen)
        (Geometry.Exterior.dualA_smooth D.toGeometry P D.exterior D.coordinates a)).subset
          fun z hz => D.patchRegion_dom P hz
    constructor
    · have h₁ : Reg (D.patchRegion P V) n fun z => ∑ a, ∑ b, partTwo a b
          (u ((D.phaseA P z,z.2.2),(D.mapA P z).2) (projIcc 0 S D.pos.le z.1)) •
            two ((D.dualA P a z).smulRight (D.dualA P b z)) :=
        reg_frameTwo hU hd fun a b => hc.post hU (partTwo a b)
      refine h₁.congr hU fun z hz => ?_
      have h₂ := (D.split_patch P ⟨z.1,hz.1.1⟩ hu he (x := z.2.1) hz.1.2.2 hz.2).1
      rw [projIcc_of_mem D.pos.le hz.1.1]
      refine h₂.trans ?_
      simp only [frameTwo,D.dualA_eq P]
      rfl
    · have h₁ : Reg (D.patchRegion P V) n fun z => ∑ a, partOne a
          (u ((D.phaseA P z,z.2.2),(D.mapA P z).2) (projIcc 0 S D.pos.le z.1)) •
            AngularGeometry.one (D.dualA P a z) :=
        reg_frameOne hU hd fun a => hc.post hU (partOne a)
      refine h₁.congr hU fun z hz => ?_
      have h₂ := (D.split_patch P ⟨z.1,hz.1.1⟩ hu he (x := z.2.1) hz.1.2.2 hz.2).2
      rw [projIcc_of_mem D.pos.le hz.1.1]
      refine h₂.trans ?_
      simp only [frameOne,D.dualA_eq P]
      rfl
  have hl (z : ℝ × Space × X) (hz : z ∈ Icc 0 S ×ˢ ((univ : Set Space) ×ˢ interior P.K)) :
      z ∈ D.patchRegion P (|D.phaseA P z|+1) ∧ D.patchRegion P (|D.phaseA P z|+1) ∈
        𝓝[Icc 0 S ×ˢ ((univ : Set Space) ×ˢ interior P.K)] z := by
    have h₁ : ContinuousOn (fun z => |D.phaseA P z|)
        (Icc 0 S ×ˢ ((univ : Set Space) ×ˢ interior P.K)) :=
      ((D.phaseA_smooth P).continuousOn.mono fun w hw =>
        ⟨hw.1,mem_univ _,P.subset (interior_subset hw.2.2)⟩).abs
    refine ⟨⟨hz,lt_add_one _⟩,?_⟩
    filter_upwards [(h₁ z hz).eventually_lt continuousWithinAt_const (lt_add_one _),
      self_mem_nhdsWithin] with w h₂ h₃
    exact ⟨h₃,h₂⟩
  exact ⟨.of_local fun z hz => ⟨_,(hl z hz).1,(hl z hz).2,(h _).1⟩,
    .of_local fun z hz => ⟨_,(hl z hz).1,(hl z hz).2,(h _).2⟩⟩

end Prepared

end Curvature.Optical.MassiveShear
