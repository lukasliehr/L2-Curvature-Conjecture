import Curvature.Coulomb.Window.SmoothCap
import Curvature.Connection.Buffer.Window
import Curvature.Geometry.SlabMetric.Curvature

/-!
# Families of slice data on a closed time interval

Shared part of `st:fm043-1:window-data` and `st:fm042-1:classical-buffer-data`. On an interval of
positive length smoothness includes smooth extensions across the time faces. By
`st:fb042-1:smooth-cap` this is the joint smoothness of the buffer spaces. On a singleton the
single slice is smooth. A normal product has future unit normal `n⁻¹∂_t` and time gradient
`-n⁻²∂_t`, and its leaves are embedded with tangent spaces the kernels of the time differential.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature

open Harmonic (X)
open Optical
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)

section Smooth
namespace Coulomb

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b t : ℝ} {f : ℝ × X → F}

/-- Smoothness of a family on `[a,b] × ℝ³`, up to the time faces if `a < b`. -/
def FamilySmooth (a b : ℝ) (f : ℝ × X → F) : Prop :=
  if a = b then ContDiff ℝ ∞ (fun x : X => f (a,x)) else Slab.Smooth (Icc a b) f

theorem familySmooth_iff (hab : a < b) : FamilySmooth a b f ↔ Slab.Smooth (Icc a b) f := by
  rw [FamilySmooth,if_neg hab.ne]

theorem familySmooth_singleton : FamilySmooth a a f ↔ ContDiff ℝ ∞ fun x : X => f (a,x) := by
  rw [FamilySmooth,if_pos rfl]

theorem FamilySmooth.slice (h : FamilySmooth a b f) (hab : a ≤ b) (ht : t ∈ Icc a b) :
    ContDiff ℝ ∞ fun x : X => f (t,x) := by
  rcases hab.eq_or_lt with rfl | hab
  · obtain rfl : t = a := le_antisymm ht.2 ht.1
    exact familySmooth_singleton.mp h
  · exact ((familySmooth_iff hab).mp h).spatial ht

/-- For a positive length this is smoothness on the closed slab. -/
theorem slab_smooth_iff [CompleteSpace F] (hab : a < b) :
    Slab.Smooth (Icc a b) f ↔ ContDiffOn ℝ ∞ f (Icc a b ×ˢ univ) :=
  ⟨fun h => h.smooth,fun h _ hz => Window.Cap.germ hab isOpen_univ h hz⟩

private theorem directions_eq : Window.directions 3 = Connection.Buffer.coordinate :=
  congrArg (Fin.cons (α := fun _ => ℝ × X) (1,0)) rfl

/-- The joint smoothness of the buffer spaces: smoothness in the interior and continuous
extensions of all mixed derivatives. -/
theorem jointSmooth_iff [CompleteSpace F] (hab : a ≤ b) :
    Connection.Buffer.JointSmooth a b f ↔ FamilySmooth a b f := by
  rcases hab.eq_or_lt with rfl | hab
  · rw [familySmooth_singleton,Connection.Buffer.JointSmooth,if_pos rfl]
    exact ⟨fun h => h.comp (contDiff_const (c := (0:ℝ)) |>.prodMk contDiff_id),
      fun h => h.comp contDiff_snd⟩
  rw [familySmooth_iff hab,Connection.Buffer.JointSmooth,if_neg hab.ne]
  constructor
  · rintro ⟨h₀,h,hp⟩ z hz
    refine (Window.smooth_cap (d := 3) hab isOpen_univ h h₀ fun α => ?_).2 z hz
    rw [directions_eq]
    exact hp α
  · intro h
    have hc := h.smooth
    have hs : Ioo a b ×ˢ (univ : Set X) ⊆ Icc a b ×ˢ univ :=
      prod_mono Ioo_subset_Icc_self Subset.rfl
    have ho : IsOpen (Ioo a b ×ˢ (univ : Set X)) := isOpen_Ioo.prod isOpen_univ
    have hu : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set X)) :=
      (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
    refine ⟨hc.continuousOn,hc.mono hs,fun α => ?_⟩
    let w := (Mixed.word α).map Connection.Buffer.coordinate
    refine ⟨fun z => iteratedFDerivWithin ℝ w.length f (Icc a b ×ˢ univ) z w.get,?_,fun z hz => ?_⟩
    · exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin w.length => ℝ × X) F
        w.get).continuous.comp_continuousOn (hc.continuousOn_iteratedFDerivWithin
          (ENat.natCast_le_of_coe_top_le_withTop le_rfl _) hu)
    · have h₁ := Sobolev.directional_eq_iteratedFDeriv ho ((hc.mono hs).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl w.length)) le_rfl w.get hz
      rw [List.ofFn_get] at h₁
      refine Eq.trans ?_ h₁.symm
      refine congrArg (fun T : (ℝ × X) [×w.length]→L[ℝ] F => T w.get) ?_
      exact iteratedFDerivWithin_eq_iteratedFDeriv hu ((hc.contDiffAt
        (mem_of_superset (ho.mem_nhds hz) hs)).of_le
          (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)) (hs hz)

end Coulomb
end Smooth

section Normal
attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "S₃" => 𝓘(ℝ,X)

variable {J : Time.Domain} (P : SlabMetric J)

/-- The geometry of a normal product `-n²dt² + h` on `J × ℝ³`, also at the time faces. The time
function has lapse n, gradient `-n⁻²∂_t` and future unit normal `T = n⁻¹∂_t`. Each leaf
`{r} × ℝ³` is smooth and embedded, and its tangent spaces are the kernels of the differential of
the time function. -/
theorem SlabMetric.normal_product :
    (∀ q : J × X, dι q (gradient A P.field (cutClock J) q) = (-((P.n (incl q))⁻¹)^2,0) ∧
      dι q (normal A P.field (cutClock J) q) = ((P.n (incl q))⁻¹,0) ∧
      P.temporal.orientation.future q (normal A P.field (cutClock J) q) ∧
      Curvature.lapse A P.field (cutClock J) q = P.n (incl q)) ∧
    ∀ r : J, Topology.IsEmbedding (slice r) ∧ ContMDiff S₃ A ∞ (slice r) ∧
      range (slice r) = {q : J × X | cutClock J q = r.val} ∧
      ∀ x : X, range (mfderiv S₃ A (slice r) x) =
        {v | mvfderiv A (cutClock J) (slice r x) v = 0} := by
  refine ⟨fun q => ⟨?_,P.normal_eq q,?_,P.lapse_eq q⟩,fun r => ⟨slice_embedding r,slice_smooth r,
    P.temporal.levels r,fun x => ?_⟩⟩
  · rw [P.clock_gradient]
    refine Prod.ext ?_ (smul_zero _)
    change -(P.n (incl q))⁻¹ * (P.n (incl q))⁻¹ = _
    ring
  · exact normal_future_oriented P.temporal.orientation P.timelike
      P.temporal.negative_gradient_future q
  · ext v
    constructor
    · rintro ⟨w,rfl⟩
      change mvfderiv A (cutClock J) (slice r x) _ = 0
      rw [ProductSlab.clock_deriv,slice_deriv]
    · intro hv
      have h : (dι (slice r x) v).1 = 0 := (ProductSlab.clock_deriv _ v).symm.trans hv
      refine ⟨(dι (slice r x) v).2,(incl_invertible (slice r x)).injective ?_⟩
      rw [slice_deriv]
      exact Prod.ext h.symm rfl

end Normal
end Curvature
