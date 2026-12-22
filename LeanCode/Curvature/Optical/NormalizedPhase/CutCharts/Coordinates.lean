import Curvature.Heat.Plane.Metric
import Curvature.Optical.NormalizedPhase.SliceTransport

/-!
# Label coordinates on the slices

For Lemma `st:fd119-1:cut-charts`. An orthonormal basis of `T_ωS²` identifies `ℝ × ℝ²` with
the labels isometrically, with the value of the phase as the first coordinate. In these
coordinates the inverse slice maps `(t,v,y) ↦ Φ_t⁻¹(v,y)` are smooth up to the caps, the
phase is v, and the time derivative at fixed labels is nV, since `Φ_t⁻¹ = F_t ∘ Φ₀⁻¹`.
-/

open Filter Set Manifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.NormalizedPhase

open Angular (Sphere Space)
open NormalData (Event Family Ψ)
open Heat.Plane (X)

/-- The coordinates `(v,y₀,y₁)` of a point of `ℝ × ℝ²`. -/
def join : (ℝ × X) ≃L[ℝ] Space :=
  (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ)).trans
    (Fin.consEquivL ℝ fun _ : Fin 3 => ℝ)).trans
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm

theorem join_zero (z : ℝ × X) : join z 0 = z.1 := rfl

theorem join_succ (z : ℝ × X) (i : Fin 2) : join z i.succ = z.2 i := rfl

theorem join_norm (z : ℝ × X) : ‖join z‖^2 = z.1^2 + ‖z.2‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
  rfl

variable {θ : Sphere} (a : AngularBasis θ)

/-- The labels with value v and covector coordinates y. -/
def label : (ℝ × X) ≃L[ℝ] PhaseSpace θ :=
  join.trans (labelIso a).symm.toContinuousLinearEquiv

theorem label_fst (z : ℝ × X) : (label a z).fst = z.1 := by
  rw [← labelIso_zero a]
  exact congrArg (fun w : Space => w 0) ((labelIso a).apply_symm_apply (join z))

theorem label_norm (z : ℝ × X) : ‖label a z‖^2 = z.1^2 + ‖z.2‖^2 := by
  rw [← join_norm]
  exact congrArg (· ^ 2) ((labelIso a).symm.norm_map (join z))

variable {τ m : ℝ} {I : Set ℝ} {P : Product τ m I} {U : Family}
    {Θ : ℝ × PhaseSpace θ → Space} {t : ℝ}

/-- The point of the slice at time t with given label coordinates. -/
def cut (Θ : ℝ × PhaseSpace θ → Space) (a : AngularBasis θ) (p : ℝ × (ℝ × X)) : Space :=
  Θ (p.1,label a p.2)

section Coordinates

variable (hΘ : SliceDiffeo I (fun p : Event => Ψ U p.1 θ p.2) Θ)
include hΘ

/-- The phase is the first label coordinate. -/
theorem cut_value (ht : t ∈ I) (z : ℝ × X) : U (t,cut Θ a (t,z),θ) = z.1 := by
  have h := congrArg WithLp.fst (hΘ.right t ht (label a z))
  exact h.trans (label_fst a z)

theorem cut_labels (ht : t ∈ I) (x : Space) : cut Θ a (t,(label a).symm (Ψ U t θ x)) = x := by
  rw [cut,(label a).apply_symm_apply]
  exact hΘ.left t ht x

theorem labels_cut (ht : t ∈ I) (z : ℝ × X) : (label a).symm (Ψ U t θ (cut Θ a (t,z))) = z := by
  rw [show Ψ U t θ (cut Θ a (t,z)) = label a z from hΘ.right t ht (label a z)]
  exact (label a).symm_apply_apply z

theorem cut_smooth : Slab.Smooth I (cut Θ a) := by
  rintro ⟨t,z⟩ ⟨ht,_⟩
  exact (hΘ.inverse_smooth (t,label a z) ⟨ht,mem_univ _⟩).precomp
    (a := fun p : ℝ × (ℝ × X) => (p.1,label a p.2)) isOpen_univ (mem_univ _)
    (contDiff_fst.prodMk ((label a).contDiff.comp contDiff_snd)).contDiffOn
    fun p hp => ⟨hp.1,mem_univ _⟩

/-- The coordinates of a slice as a diffeomorphism of `ℝ × ℝ²` and the slice. -/
theorem cut_slice (ht : t ∈ I) : ∃ e : (ℝ × X) ≃ₘ[ℝ] Space, (∀ z, e z = cut Θ a (t,z)) ∧
    ∀ x, e.symm x = (label a).symm (Ψ U t θ x) :=
  ⟨{ toFun := fun z => cut Θ a (t,z)
     invFun := fun x => (label a).symm (Ψ U t θ x)
     left_inv := labels_cut a hΘ ht
     right_inv := cut_labels a hΘ ht
     contMDiff_toFun := ((cut_smooth a hΘ).spatial ht).contMDiff
     contMDiff_invFun := ((label a).symm.contDiff.comp (hΘ.smooth.spatial ht)).contMDiff },
    fun _ => rfl,fun _ => rfl⟩

/-- The spatial differential of the coordinates. -/
theorem cut_deriv (ht : t ∈ I) (z w : ℝ × X) :
    fderiv ℝ (fun z => cut Θ a (t,z)) z w =
      fderiv ℝ (fun y => Θ (t,y)) (label a z) (label a w) := by
  have hd := ((hΘ.differentiable ht).2 (label a z)).hasFDerivAt.comp z (label a).hasFDerivAt
  exact DFunLike.congr_fun hd.fderiv w

/-- The comparison with `e_ω` in label coordinates. -/
theorem cut_bounds (ht : t ∈ I) {c C : ℝ} (hc : ∀ y Y : PhaseSpace θ,
      c * ‖Y‖^2 ≤ P.h (t,Θ (t,y)) (fderiv ℝ (fun y => Θ (t,y)) y Y)
        (fderiv ℝ (fun y => Θ (t,y)) y Y) ∧
      P.h (t,Θ (t,y)) (fderiv ℝ (fun y => Θ (t,y)) y Y) (fderiv ℝ (fun y => Θ (t,y)) y Y) ≤
        C * ‖Y‖^2) (z w : ℝ × X) :
    c * (w.1^2 + ‖w.2‖^2) ≤ P.h (t,cut Θ a (t,z)) (fderiv ℝ (fun z => cut Θ a (t,z)) z w)
        (fderiv ℝ (fun z => cut Θ a (t,z)) z w) ∧
      P.h (t,cut Θ a (t,z)) (fderiv ℝ (fun z => cut Θ a (t,z)) z w)
        (fderiv ℝ (fun z => cut Θ a (t,z)) z w) ≤ C * (w.1^2 + ‖w.2‖^2) := by
  rw [cut_deriv a hΘ ht,← label_norm a]
  exact hc (label a z) (label a w)

/-- At fixed labels the points move with velocity nV. -/
theorem cut_velocity (h : Phase P U) (ht : t ∈ I) (z : ℝ × X) :
    HasDerivWithinAt (fun s => cut Θ a (s,z)) (P.velocity U θ (t,cut Θ a (t,z))) I t := by
  obtain ⟨F,G,hF,-⟩ := (Phase.flow.{0} h θ).2
  have h0 : (0:ℝ) ∈ I := Prefix.zero_mem P.time.1 P.interval
  have he (s : ℝ) (hs : s ∈ I) : cut Θ a (s,z) = F (s,cut Θ a (0,z)) := by
    have hl := labels_constant h hF hs (cut Θ a (0,z))
    rw [show Ψ U 0 θ (cut Θ a (0,z)) = label a z from hΘ.right 0 h0 (label a z)] at hl
    have hr := hΘ.left s hs (F (s,cut Θ a (0,z)))
    dsimp only at hr
    rw [hl] at hr
    exact hr
  rw [he t ht]
  exact (hF.solution (cut Θ a (0,z)) t ht).congr he (he t ht)

end Coordinates

end Curvature.Optical.NormalizedPhase
