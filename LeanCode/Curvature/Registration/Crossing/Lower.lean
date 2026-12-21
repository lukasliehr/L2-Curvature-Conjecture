import Curvature.Registration.Crossing.Margins
import Curvature.Registration.Setting

/-!
# Normal lines in a lower comparison cone

In the comparison step of Proposition 32.10 the extended inverse
already exists. The velocity to estimate is that of the original
registration field on the inverse image of the cylinder. The metric
identity for this field below the cut will follow from transport.

See `sc:registration:crossing-cap`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf inclusion Model)
open Scalar (Target)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] {T : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {P : Type*} [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
    [ChartedSpace Target P] [IsManifold D₄ ∞ P]

variable {h : Physical I g J t F 0 T γ} {c : J} {R : Reference P}
    {Y : M → Target} {L : ∀ p : M, TangentSpace I p →L[ℝ] Target}

namespace Crossing

open Metric

variable {b R₀ Cb C Γ δ w : ℝ} {e : OpenPartialHomeomorph M Model}
    {ψ : Model → M} {ψb : X → M} {W V : Set M} {D : Gauge.Map}
    {d : Setting h c R} {f : Registered d}


theorem lower_cone {z : Model} (ht : z.1 ∈ Ioc (b-δ) b) (hx : ‖z.2‖ < (radius R₀ Cb T) z.1) :
    Einstein.spacetime z ∈ Gauge.cone b ((radius R₀ Cb T) b) Cb δ := by
  refine ⟨ht.1,ht.2,?_⟩
  change ‖Einstein.spacePart (Einstein.point z.1 z.2)‖ < (radius R₀ Cb T) b - Cb * (b-z.1)
  rw [Einstein.spacePart_point]
  unfold radius at hx ⊢
  linarith

variable (Hc : CommonInverse I t f.Y d.U₁ b T (radius R₀ Cb T) ψ ψb W e) (hr : Radius R₀ Cb b T)
include Hc hr

theorem lower_width (hb : 0 < b) (hδ : 0 < δ) (ho : IsOpen V)
    (hk : ∀ x ∈ closedBall (0:X) ((radius R₀ Cb T) b), ψb x ∈ V) :
    ∃ w : ℝ, 0 < w ∧ w < b ∧ w ≤ δ ∧
      ∀ z : Model, z.1 ∈ Icc (b-w) b → ‖z.2‖ < (radius R₀ Cb T) z.1 → z ∈ e.target ∧ e.symm z ∈ V := by
  let U := e.target ∩ e.symm ⁻¹' V
  have hu : IsOpen U := e.continuousOn_symm.isOpen_inter_preimage e.open_target ho
  have hh (x : X) (hx : x ∈ closedBall 0 ((radius R₀ Cb T) b)) : (b,x) ∈ U :=
    ⟨(Hc.cap _ hx).1,show e.symm (b,x) ∈ V by rw [(Hc.cap _ hx).2]; exact hk x hx⟩
  obtain ⟨a,ha,hA⟩ := expanding_box hr.continuous.continuousAt hr.positive hu hh
  obtain ⟨w,hw,hw'⟩ := exists_between (lt_min hb (lt_min hδ ha))
  obtain ⟨hwb,hwd,hwa⟩ := (show w < b ∧ w < δ ∧ w < a from by simpa [lt_min_iff] using hw')
  refine ⟨w,hw,hwb,hwd.le,fun z hz hx => hA z ?_ (hx.le.trans (le_max_right _ _))⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hz.2)]
  linarith [hz.1]

theorem lower_line (hwb : w < b) (hC : C < Cb)
    (hbox : ∀ z : Model, z.1 ∈ Icc (b-w) b → ‖z.2‖ < (radius R₀ Cb T) z.1 → z ∈ e.target ∧ e.symm z ∈ V)
    (hv : ∀ p ∈ V, ‖mvfderiv I (spatial f.Y) p (normalVelocity I g t p)‖ < C)
    (z : Model) (hz : z.1 ∈ Ioo (b-w) b) (hx : ‖z.2‖ < (radius R₀ Cb T) z.1) :
    ∃ x : N, F (z.1,x) = e.symm z ∧ ∀ s ∈ Icc z.1 b,
      ‖spatial f.Y (F (s,x))‖ < (radius R₀ Cb T) s ∧ e.symm (s,spatial f.Y (F (s,x))) = F (s,x) ∧
      F (s,x) ∈ V := by
  let x := h.param.label (e.symm z)
  let q := fun r => F (r,x)
  have heq : F (z.1,x) = e.symm z := by
    have hu := h.param.homeo.apply_symm_apply (e.symm z)
    change F ((h.param.homeo.symm (e.symm z)).1.val,x) = e.symm z at hu
    rwa [h.param.fst_inverse,Hc.time (hbox z (Ioo_subset_Icc_self hz) hx).1] at hu
  have hs : Icc z.1 b ⊆ Icc (b-w) b := Icc_subset_Icc_left hz.1.le
  have hb (r) (hu : r ∈ Icc z.1 b) (y) (hy : ‖y‖ < (radius R₀ Cb T) r) : (r,y) ∈ e.target :=
    (hbox (r,y) (hs hu) hy).1
  have B : BallSection t (spatial f.Y) e.symm z.1 b (radius R₀ Cb T) := by
    refine ⟨e.continuousOn_symm.mono (fun _ hm => hb _ hm.1 _ hm.2),
      fun r hu y hy => Hc.right (hb r hu y hy),?_⟩
    exact fun r hu y hy => ⟨e.source,e.open_source.mem_nhds (e.map_target (hb r hu y hy)),
      by have hi := e.injOn; rw [Hc.eq] at hi; exact hi⟩
  refine ⟨x,heq,fun s hs' => ?_⟩
  have hsub : uIcc z.1 s ⊆ Icc z.1 b := by
    rw [uIcc_of_le hs'.1]
    exact Icc_subset_Icc_right hs'.2
  have hJ : uIcc z.1 s ⊆ J.carrier := by
    rw [h.interval]
    exact (hsub.trans hs).trans (Icc_subset_Icc (sub_pos.mpr hwb).le hr.lower.2.le)
  have hd := (spatial_smooth f.solution.smooth).mdifferentiable (by simp)
  have hsp (r : ℝ) (hr' : r ∈ uIcc z.1 s) : ‖z.2‖ + C * |r-z.1| < (radius R₀ Cb T) r := by
    have hle := (hsub hr').1
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    unfold radius at hx ⊢
    linarith [mul_le_mul_of_nonneg_right hC.le (sub_nonneg.mpr hle)]
  have hh := B.trajectory (left_mem_Icc.mpr hz.2.le) hs' hx hr.continuous.continuousOn
    ((h.param.orbit x).path.continuousOn.mono hJ)
    (fun r hr' => h.param.level _ (hJ hr') x) heq
    (fun _ hr' => (h.coordinate_velocity hd x (hJ hr')).mono hJ)
    (fun r hr' hin hq => by
      have hm := (hbox (r,spatial f.Y (q r)) (hs (hsub hr')) hin).2
      rw [hq] at hm
      exact (hv _ hm).le)
    hsp
  have hm := (hbox (s,spatial f.Y (q s)) (hs hs') hh.1).2
  rw [hh.2.1] at hm
  exact ⟨hh.1,hh.2.1,hm⟩

end Crossing
end Curvature.Registration
