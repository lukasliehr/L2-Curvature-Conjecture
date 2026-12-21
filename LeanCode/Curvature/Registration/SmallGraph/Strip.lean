import Curvature.Registration.SmallGraph

/-!
# The fixed ball and the terminal core

For `st:fe001-1:graphs` restrict the continued lift to the full
closed interval times the fixed ball of radius three. Strict increase
of height includes the lower face, where the branch was extended by
limits. The core of radius one remains inside radius two under the
physical normal transport.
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

namespace SmallGraph

open Sobolev (axis)

variable {d : Setting h c R} {f : Registered d} {a B A ε b : ℝ} {pstar : X → M}
    {ψ : Model → M} {η : Model → ℝ}

open Metric

def strip (T : ℝ) : Set Model := Icc 0 T ×ˢ ball 0 3

variable {φ : Model → M} {κ : Model → ℝ} (ctrl : Control f a ε A B pstar)
    (br : Branch I g t f.Y R.G R.ν d.U₁ (margin f a) pstar 0 T ψ η)
    (ext : Crossing.Conclusion f 4 5 0 4 4 ψ η φ κ)

include ctrl in
theorem strip_subset : strip T ⊆ ballDomain 0 T (radius 4 5 T) := by
  intro z hz
  exact ⟨hz.1,(mem_ball_zero_iff.mp hz.2).trans
    (delta_radius ctrl.height ctrl.error ctrl.acc ctrl.one h.lt ctrl.short hz.1).1⟩

include ctrl br ext

theorem strip_registration : R1 I g t f.Y R.G R.ν d.U₁ (φ '' strip T) := by
  have hh := Crossing.initial_face h d.smooth f.solution.smooth f.solution.extensions d.axis
    (br.radius_data ctrl.radius_pos) (ctrl.bounds br) ext.toExtension ext.data
  have he : φ '' strip T = (φ '' ballDomain 0 T (radius 4 5 T)) ∩
      (spatial f.Y) ⁻¹' ball 0 3 := by
    ext p
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hm := strip_subset ctrl hz
      have hs : spatial f.Y (φ z) = z.2 := congrArg Prod.snd (ext.on_ball.left z hm)
      exact ⟨⟨z,hm,rfl⟩,show spatial f.Y (φ z) ∈ ball 0 3 by rw [hs]; exact hz.2⟩
    · rintro ⟨⟨z,hz,rfl⟩,hh⟩
      have hs : spatial f.Y (φ z) = z.2 := congrArg Prod.snd (ext.on_ball.left z hz)
      exact ⟨z,⟨hz.1,hs ▸ (show spatial f.Y (φ z) ∈ ball 0 3 from hh)⟩,rfl⟩
  rw [he]
  refine ⟨hh.2.openSet.inter (isOpen_ball.preimage (spatial_smooth f.solution.smooth).continuous),
    fun p hp => hh.2.atPoint p hp.1⟩

theorem strip_increasing {x : X} (hx : x ∈ ball (0:X) 3) :
    StrictMonoOn (fun s => κ (s,x)) (Icc 0 T) := by
  have hr := br.radius_data ctrl.radius_pos
  have hm (s : ℝ) (hs : s ∈ Ioc 0 T) : (s,x) ∈ graphDomain 0 T (radius 4 5 T) :=
    ⟨hs,(strip_subset ctrl (show (s,x) ∈ strip T from ⟨Ioc_subset_Icc_self hs,hx⟩)).2⟩
  have hinc (s r : ℝ) (hs : s ∈ Ioc 0 T) (hr' : r ∈ Ioc 0 T) (hst : s < r) :
      κ (s,x) < κ (r,x) := by
    rw [ext.height_old (hm s hs),ext.height_old (hm r hr')]
    exact br.toGraph.vertical_lt h d.smooth f.solution.smooth d.axis hr (hm s hs) (hm r hr') hst
  intro s hs r hr' hsr
  have hh : r ∈ Ioc 0 T := ⟨hs.1.trans_lt hsr,hr'.2⟩
  rcases hs.1.eq_or_lt with he|ht
  · subst s
    obtain ⟨u,hu,hu'⟩ := exists_between hsr
    have hu₀ : u ∈ Ioc 0 T := ⟨hu,hu'.le.trans hr'.2⟩
    have hx' : x ∈ closedBall (0:X) (radius 4 5 T 0) :=
      mem_closedBall_zero_iff.mpr (strip_subset ctrl
        (show ((0:ℝ),x) ∈ strip T from ⟨hs,hx⟩)).2.le
    refine lt_of_le_of_lt (b := κ (u,x)) (le_of_tendsto (ext.height_limit x hx') ?_)
      (hinc u r hu₀ hh hu')
    filter_upwards [Ioo_mem_nhdsGT hu] with t ht
    have ht' : t ∈ Ioc 0 T := ⟨ht.1,ht.2.le.trans hu₀.2⟩
    rw [← ext.height_old (hm t ht')]
    exact (hinc _ _ ht' hu₀ ht.2).le
  exact hinc s r ⟨ht,hs.2⟩ hh hsr

theorem strip_injective : InjOn f.Y (φ '' strip T) := by
  rintro _ ⟨⟨s,x⟩,hs,rfl⟩ _ ⟨⟨r,y⟩,hr,rfl⟩ he
  rw [ext.on_ball.value _ (strip_subset ctrl hs),ext.on_ball.value _ (strip_subset ctrl hr)] at he
  have hxy : x = y := by simpa using congrArg Einstein.spacePart he
  subst y
  have hh : κ (s,x) = κ (r,x) := congrArg (fun z : Target => z 0) he
  have hsr : s = r := (strip_increasing ctrl br ext hs.2).injOn hs.1 hr.1 hh
  rw [hsr]

omit br in
theorem transported_core (top : ∀ x : X, ‖x‖ < 4 → φ (T,x) = pstar x)
    {x : X} (hx : ‖x‖ < 1) {s : ℝ} (hs : s ∈ Icc 0 T) :
    let q := F (s,h.param.label (pstar x))
    q ∈ φ '' strip T ∧ ‖spatial f.Y q‖ < 2 := by
  let z := h.param.label (pstar x)
  let q := fun r => F (r,z)
  have he : q T = φ (T,x) := by
    have hu := h.param.homeo.apply_symm_apply (φ (T,x))
    have ht := right_mem_Icc.mpr h.lt.le
    have hx' := strip_subset ctrl (show (T,x) ∈ strip T from
      ⟨ht,mem_ball_zero_iff.mpr (by linarith)⟩)
    have h₀ := top x (by linarith)
    change F ((h.param.homeo.symm (φ (T,x))).1.val,h.param.label (φ (T,x))) = φ (T,x) at hu
    rw [h.param.fst_inverse,ext.on_ball.time _ hx'] at hu
    rw [h₀] at hu ⊢
    exact hu
  have hsec : BallSection t (spatial f.Y) φ 0 T (radius 4 5 T) := by
    refine ⟨ext.on_ball.continuous,fun r h' y hy => ext.on_ball.left (r,y) ⟨h',hy⟩,?_⟩
    exact fun r h' y hy => coordinate_injection f _
      (ext.data _ (Crossing.ball_subset_edge
        (show (r,y) ∈ ballDomain 0 T (radius 4 5 T) from ⟨h',hy⟩))).r1
  have ht := right_mem_Icc.mpr h.lt.le
  have hu : uIcc T s ⊆ Icc 0 T := uIcc_subset_Icc ht hs
  have hJ := hu.trans h.interval.ge
  have hs₀ := (delta_estimates ctrl.height ctrl.error ctrl.acc ctrl.one h.lt.le ctrl.short).2.2.2.2.2.2
  have hu' (r) (hr : r ∈ uIcc T s) : ‖x‖ + 4*|r-T| < 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (hu hr).2)]
    linarith [(hu hr).1]
  have hD (r) (hr : r ∈ Icc 0 T) :=
    (delta_radius ctrl.height ctrl.error ctrl.acc ctrl.one h.lt ctrl.short hr).1
  have hv := (spatial_smooth f.solution.smooth).mdifferentiable (by simp)
  have hh := hsec.trajectory ht hs (x₀ := x) (by linarith [hD T ht])
    (by unfold radius; fun_prop) ((h.param.orbit z).path.continuousOn.mono hJ)
    (fun r hr => h.param.level _ (hJ hr) z) he
    (fun _ hr => (h.coordinate_velocity hv z (hJ hr)).mono hJ)
    (L := 4) (fun r hr hr' hq => by
      have H := ext.bounds.velocity h
        (show (r,spatial f.Y (q r)) ∈ ballDomain 0 T (radius 4 5 T) from ⟨hu hr,hr'⟩)
      rw [hq] at H
      exact H) (fun r hr => (hu' r hr).trans (by linarith [hD r (hu hr)]))
  have hk : ‖spatial f.Y (q s)‖ < 2 := by
    have hm := hu' s right_mem_uIcc
    linarith [hh.2.2,norm_le_norm_sub_add (spatial f.Y (q s)) x]
  exact ⟨⟨(s,spatial f.Y (q s)),⟨hs,mem_ball_zero_iff.mpr (by linarith)⟩,hh.2.1⟩,hk⟩

end SmallGraph
end Curvature.Registration
