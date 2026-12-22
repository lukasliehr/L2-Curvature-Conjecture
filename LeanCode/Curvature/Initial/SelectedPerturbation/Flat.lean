import Curvature.Initial.SelectedPerturbation.Round

/-!
# Round sizes of the flat spatial gradient

A unit-speed great circle has ambient acceleration equal to minus
the position. Polarization therefore gives the negative round
metric times the position vector for the ordinary inclusion.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Initial.SelectedPerturbation
open Angular (Sphere Space planeAt)
open Parabolic.Graph (Field)
open CapArea (Frame frame)
open Inversion (Seed Sign p q)
open Optical.NormalData (plus minus signs)
open Sobolev (axis directional)
open Coercivity (radial jet square size)
open PhysicalVelocity (angular derivative correction)
open FIO.Coercivity (AnnularBound)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {g h : Field} {u : Seed} {w : Sphere} {x : Space} {σ : Sign}
    {j n : ℕ} {a b C K ε : ℝ} {f : Sphere → ℝ}
local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

def inclusion (w : Sphere) := w.val

theorem coordinate (i : Fin 3) : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun w : Sphere => w.val i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp (contMDiff_coe_sphere (n := 2))

theorem diagonal (v : planeAt w) (hv : ‖v‖ = 1) (i : Fin 3) :
    AngularChain.d (fun z : Sphere => z.val i) w v = v.val i ∧
      AngularChain.H (fun z : Sphere => z.val i) w v v = -w.val i := by
  let d := SelectedRound.direction v hv
  exact (d.round_jet (coordinate i w)).eq
    (d.arc_jet.linear (EuclideanSpace.proj (𝕜 := ℝ) i)) .rfl

theorem hessian (v e : planeAt w) (hv : ‖v‖ = 1) (he : ‖e‖ = 1) (i : Fin 3) :
    AngularChain.H (fun z : Sphere => z.val i) w v e = -(w.val i * ⟪v,e⟫) := by
  let V : Seed := fun z => z.2.val i
  have hc : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ V (0,w) := ((coordinate i).comp (show ContMDiff I (𝓡 2) ∞ (Prod.snd : Space × Sphere → Sphere) from contMDiff_snd)) (0,w)
  let L : (planeAt w) →L[ℝ] (planeAt w) →L[ℝ] ℝ := innerSL ℝ
  let B := SelectedRound.form V w 0 + w.val i • L
  have hb (a b : planeAt w) :
      B a b = AngularChain.H (fun z : Sphere => z.val i) w a b + w.val i * ⟪a,b⟫ := rfl
  have hs (a b : planeAt w) : B a b = B b a := by
    rw [hb,hb,real_inner_comm]
    exact congrArg (· + _) (SelectedRound.symmetric hc a b)
  have hh (a : planeAt w) (ha : ‖a‖ = 1) : |B a a| ≤ 0 := by
    rw [hb,(diagonal a ha i).2,real_inner_self_eq_norm_sq,ha]
    simp
  have hr := SelectedRound.polarize B hh hs v e hv he
  rw [hb] at hr
  exact eq_neg_of_add_eq_zero_left (abs_nonpos_iff.mp hr)

private theorem flat_first (w : Sphere) (a : Fin 1 → Fin 2) :
    Bounds.value (Bounds.jets inclusion 1 w) (fun k => frame w (a k)) =
      (frame w (a 0)).val := by
  refine PiLp.ext fun i => ?_
  have he := (diagonal (frame w (a 0)) ((frame w).norm_eq_one _) i).1
  change jet (fun z : Sphere => z.val i) 1 w.val _ = _
  rw [Coercivity.jet_first]
  exact he

private theorem flat_second (w : Sphere) (a : Fin 2 → Fin 2) :
    Bounds.value (Bounds.jets inclusion 2 w) (fun k => frame w (a k)) =
      if a 0 = a 1 then -w.val else 0 := by
  refine PiLp.ext fun i => ?_
  let b := frame w
  have ht := (AngularChain.scalar (coordinate i w) (b (a 0)) (b (a 1))).2
  have hn := hessian (b (a 0)) (b (a 1)) (b.norm_eq_one _) (b.norm_eq_one _) i
  rw [orthonormal_iff_ite.mp b.orthonormal] at hn
  change jet (fun z : Sphere => z.val i) 2 w.val (fun j => (b (a j)).val) = _
  rw [show (fun j => (b (a j)).val) = ![(b (a 0)).val,(b (a 1)).val] by
    funext j; fin_cases j <;> rfl,ht,hn]
  split <;> simp_all only [mul_one,mul_zero,PiLp.neg_apply,PiLp.zero_apply,neg_zero,if_pos]

theorem inclusion_zero (w : Sphere) : angular inclusion w 0 = 1 := by
  have h : Bounds.value (Bounds.jets inclusion 0 w)
      (fun _ : Fin 0 => frame w 0) = w.val :=
    PiLp.ext fun _ => Coercivity.jet_zero ..
  apply (sq_eq_sq₀ (show 0 ≤ angular inclusion w 0 from Real.sqrt_nonneg _) zero_le_one).mp
  rw [angular,Bounds.length_sq,Fintype.sum_subsingleton _ Fin.elim0]
  have he : (fun k : Fin 0 => frame w (Fin.elim0 k)) = fun _ => frame w 0 :=
    Subsingleton.elim _ _
  rw [he,h,norm_eq_of_mem_sphere]

theorem inclusion_one (w : Sphere) : angular inclusion w 1 = √2 := by
  apply (sq_eq_sq₀ (show 0 ≤ angular inclusion w 1 from Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [angular,Bounds.length_sq,Real.sq_sqrt (by norm_num)]
  have h (i : Fin 2) : ‖(frame w i).val‖ = 1 := (frame w).norm_eq_one _
  simp [flat_first,h]

theorem inclusion_two (w : Sphere) : angular inclusion w 2 = √2 := by
  apply (sq_eq_sq₀ (show 0 ≤ angular inclusion w 2 from Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [angular,Bounds.length_sq,Real.sq_sqrt (by norm_num)]
  simp_rw [flat_second]
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 2 => Fin 2)),Fintype.sum_prod_type,
    Finset.sum_comm]
  have h (a : Fin 1 → Fin 2) :
      ∑ i : Fin 2, ‖(if i = a 0 then -w.val else (0 : Space))‖^2 = 1 := by
    simp [apply_ite norm,ite_pow,norm_eq_of_mem_sphere]
  simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_one,h,Finset.sum_const,
    Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,pow_one,mul_one]

end Curvature.Initial.SelectedPerturbation
