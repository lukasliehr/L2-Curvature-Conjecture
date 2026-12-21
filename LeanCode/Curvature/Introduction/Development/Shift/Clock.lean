import Curvature.Introduction.Development.Shift.Time
import Curvature.Geometry.NormalProduct

/-!
# Geometry of the translated clock

Steps 1–3 of `st:main:restriction`. Subtracting the initial time preserves
the clock differential, lapse, normal, causal curves and Cauchy test.
The normal orbits are reparametrized by addition of the initial time.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {t : M → ℝ} {K : Time.Domain} {s : ℝ}

def shiftedClock (t : M → ℝ) (s : ℝ) (p : M) := t p - s

theorem smooth_shiftedClock (ht : SmoothScalar I t) (s : ℝ) : SmoothScalar I (shiftedClock t s) := by
  intro p a hp
  obtain ⟨f,U,D⟩ := ht p a hp
  refine ⟨fun y => f y - s,U,D.isOpen,D.mem,D.smooth.sub contDiffOn_const,fun z hz hu => ?_⟩
  rw [D.agrees z hz hu]
  rfl

omit [TopologicalSpace M] in
theorem shiftedClock_level (p : M) (τ : ℝ) :
    shiftedClock t s p = τ ↔ t p = s + τ := by
  rw [shiftedClock,sub_eq_iff_eq_add']

namespace Space

variable [FiniteDimensional ℝ E] [∀ r : K, ChartedSpace X (Leaf K t r)]
    (h : Space I g K t) (hs : IsLeast K.carrier s)

include h

theorem shiftedClock_range : range (shiftedClock t s) = (K.rebase hs).carrier := by
  rw [K.rebase_carrier hs,← h.onto,← range_comp]
  rfl

theorem shiftedClock_mem (p : M) : shiftedClock t s p ∈ (K.rebase hs).carrier :=
  by rw [← h.shiftedClock_range hs]; exact mem_range_self p

theorem shiftedClock_d (s : ℝ) (p : M) : mvfderiv I (shiftedClock t s) p = mvfderiv I t p := by
  have hd := (hasDerivAt_id' (t p)).sub_const s
  have he := mfderiv_comp p hd.differentiableAt.mdifferentiableAt
    (h.slab.clock.mdifferentiable one_ne_zero p)
  rw [mfderiv_eq_fderiv,hd.hasFDerivAt.fderiv] at he
  ext v
  refine (DFunLike.congr_fun he v).trans ?_
  change mvfderiv I t p v • (1 : ℝ) = _
  rw [smul_eq_mul,mul_one]

theorem shifted_gradient (s : ℝ) (p : M) :
    gradient I g (shiftedClock t s) p = gradient I g t p := by
  rw [gradient,gradient,h.shiftedClock_d]

theorem shifted_square (s : ℝ) (p : M) :
    clockSquare I g (shiftedClock t s) p = clockSquare I g t p := by
  rw [clockSquare,clockSquare,h.shifted_gradient]

theorem shifted_lapse (s : ℝ) (p : M) :
    lapse I g (shiftedClock t s) p = lapse I g t p := by
  rw [lapse,lapse,h.shifted_square]

theorem shifted_normal (s : ℝ) :
    normal I g (shiftedClock t s) = normal I g t := by
  funext p
  rw [normal,normal,h.shifted_lapse,h.shifted_gradient]

theorem shifted_velocity (s : ℝ) (p : M) :
    normalVelocity I g (shiftedClock t s) p = normalVelocity I g t p := by
  rw [normalVelocity,normalVelocity,h.shifted_lapse,h.shifted_normal]

theorem shifted_cauchy
    (hall : ∀ r ∈ K.carrier, Causal.Cauchy I g (normal I g t) (I.boundary M) t r) :
    ∀ τ ∈ (K.rebase hs).carrier, Causal.Cauchy I g (normal I g (shiftedClock t s))
      (I.boundary M) (shiftedClock t s) τ := by
  intro τ hτ
  rw [h.shifted_normal]
  intro D γ hγ
  simpa only [shiftedClock_level] using hall (s + τ) hτ D γ hγ

theorem shifted_orbit {γ : ℝ → M} (H : Orbit I g t K.carrier γ) :
    Orbit I g (shiftedClock t s) (K.rebase hs).carrier (fun τ => γ (s+τ)) := by
  let L := fun τ => s + τ
  have hm : MapsTo L (K.rebase hs).carrier K.carrier := fun _ hτ => hτ
  have hc : ContMDiff R R 1 L := contMDiff_iff_contDiff.mpr (by unfold L; fun_prop)
  refine ⟨H.path.comp hc.contMDiffOn hm,fun τ hτ => (shiftedClock_level _ _).mpr
    (H.level _ (hm hτ)),fun τ hτ => ?_⟩
  have hd : HasDerivAt L 1 τ := (hasDerivAt_id' _).const_add s
  have hi := (K.rebase hs).uniqueDiff
  have hh := mfderivWithin_comp τ (H.path.mdifferentiableOn one_ne_zero _ (hm hτ))
    (hc.contMDiffOn.mdifferentiableOn one_ne_zero _ hτ) hm (hi.uniqueMDiffOn _ hτ)
  rw [mfderivWithin_eq_fderivWithin,hd.hasFDerivAt.hasFDerivWithinAt.fderivWithin (hi _ hτ)] at hh
  refine (DFunLike.congr_fun hh (1:ℝ)).trans ?_
  change mfderivWithin R I γ K.carrier (L τ) ((1:ℝ) • (1:ℝ)) = _
  rw [one_smul,H.velocity _ (hm hτ),h.shifted_velocity]

end Space
end Curvature.Temporal
