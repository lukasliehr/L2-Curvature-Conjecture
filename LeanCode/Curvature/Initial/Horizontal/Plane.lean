import Curvature.Initial.Horizontal.Plane.Power

/-!
# The Fourier isometry for the plane resolvent scale

Lemma `st:fd062-2:plane`. The unique preimage norm agrees with
the order-dr Sobolev norm. The equality of ranges is in ordinary
physical space and includes the endpoint r=1.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real
noncomputable section

namespace Curvature.Initial.Horizontal.Plane
open Sobolev (Hs)
open Heat.Scale (power rangeNorm)
set_option backward.isDefEq.respectTransparency false

variable {d r : ℝ} (hd : 0 < d) (hr : r ∈ Ioc (0:ℝ) 1)

theorem realization (u : H) :
    power (positive hd) (r/2) u =
      Hs.physical (mul_nonneg hd.le hr.1.le) (lift (d*r) u) := by
  apply unitary.injective
  apply Lp.ext
  refine (power_frequency hd (half_pos hr.1).le u).trans ?_
  rw [show -(2*d*(r/2)) = -(d*r) by ring]
  exact (Hs.fourier_physical (mul_nonneg hd.le hr.1.le) (lift (d*r) u)).symm

theorem range :
    Set.range (power (positive hd) (r/2)) =
      Set.range (Hs.physical (d := 2) (E := ℂ) (mul_nonneg hd.le hr.1.le)) := by
  ext f
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨_,(realization hd hr u).symm⟩
  · rintro ⟨u,rfl⟩
    exact ⟨(lift (d*r)).symm u,by rw [realization hd hr,LinearIsometryEquiv.apply_symm_apply]⟩

theorem isometry (f : Space (d*r)) :
    rangeNorm (positive hd) r (Hs.physical (mul_nonneg hd.le hr.1.le) f) = ‖f‖ₑ := by
  obtain ⟨u,rfl⟩ := (lift (d*r)).surjective f
  rw [← realization hd hr,Heat.Scale.rangeNorm_apply _ (injective hd) hr,← ofReal_norm,
    ← ofReal_norm,LinearIsometryEquiv.norm_map]

theorem off_range {f : H}
    (h : f ∉ Set.range (Hs.physical (d := 2) (E := ℂ) (mul_nonneg hd.le hr.1.le))) :
    rangeNorm (positive hd) r f = ⊤ := by
  rw [← range hd hr] at h
  exact dif_neg h

end Curvature.Initial.Horizontal.Plane
