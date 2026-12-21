import Curvature.Einstein.State.Energy.Coefficients

/-!
# Realizing the signed pointwise equation in L²

For `st:fd029-1:normalized-energy`, fix the time before passing from
the pointwise equation to physical classes. Reversing time gives one
factor of σ in every row of the equation. It disappears in the norm
of the forcing term.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal BoundedContinuousFunction ContDiff Topology Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (axis MultiIndex Hs L2Class indices)
open Reduction (E Op State)

namespace Energy

variable {L : Region} {T M σ t : ℝ} {G : Field E} {Z F : Field State}
    (c : Coefficients L M T σ G)

theorem physical_equation (ht : t ∈ Icc 0 T) {u : H₁} {v f : L₂}
    (hw : ∀ j, (Wave.weakD j u : Domain → State) =ᵐ[volume] spatial Z j (σ*t))
    (hv : (v : Domain → State) =ᵐ[volume]
      fun x => σ • derivWithin (fun s => Z s x) (Icc (-T) T) (σ*t))
    (hf : (f : Domain → State) =ᵐ[volume] fun x => σ • F (σ*t) x)
    (he : ∀ x, Reduction.A₀ (G (σ*t) x) (derivWithin (fun s => Z s x) (Icc (-T) T) (σ*t)) +
      ∑ j, Reduction.A (G (σ*t) x) j (spatial Z j (σ*t) x) = F (σ*t) x) :
    Wave.multiply (c.a t) v + (∑ j, Wave.multiply (c.b j t) (Wave.weakD j u)) = f := by
  let w := fun j => Wave.multiply (c.b j t) (Wave.weakD j u)
  have hc : ∀ j, (w j : Domain → State) =ᵐ[volume]
      fun x => σ • Reduction.A (G (σ*t) x) j (spatial Z j (σ*t) x) := by
    intro j
    filter_upwards [Wave.multiply_ae (c.b j t) (Wave.weakD j u),hw j] with x hx h'
    unfold w
    rw [hx,h',c.space _ ht]
    rfl
  apply Lp.ext
  refine (Lp.coeFn_add _ _).trans ?_
  filter_upwards [Wave.multiply_ae (c.a t) v,hv,hf,Lp.coeFn_finsetSum Finset.univ w,
    (eventually_all_finset Finset.univ).mpr (fun j _ => hc j)] with x hx hvx hfx hsum hall
  change Wave.multiply (c.a t) v x + ((∑ j, w j) : L₂) x = f x
  rw [hx,hvx,hfx,c.time _ ht,map_smul,hsum,Finset.sum_apply,
    Finset.sum_congr rfl hall,← Finset.smul_sum,← smul_add,he x]

theorem signed_classes (hT : 0 < T) (hσ : σ = -1 ∨ σ = 1)
    (hZ : Curve (Icc (-T) T) ⊤ Z) (hF : L2Path (Icc (-T) T) 0 F)
    (he : ∀ t ∈ Icc (-T) T, ∀ x,
      Reduction.A₀ (G t x) (derivWithin (fun s => Z s x) (Icc (-T) T) t) +
        ∑ j, Reduction.A (G t x) j (spatial Z j t x) = F t x) :
    ∃ (u : ℝ → H₁) (v f : ℝ → L₂),
      ContinuousOn u (Icc 0 T) ∧ ContinuousOn v (Icc 0 T) ∧ ContinuousOn f (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => Wave.value (u s)) (v t) (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T, Wave.multiply (c.a t) (v t) +
        (∑ j, Wave.multiply (c.b j t) (Wave.weakD j (u t))) = f t) ∧
      (∀ t ∈ Icc 0 T, ‖Wave.value (u t)‖ = (eLpNorm (Z (σ*t)) 2 volume).toReal) ∧
      (∀ t ∈ Icc 0 T, ‖f t‖ = (eLpNorm (F (σ*t)) 2 volume).toReal) := by
  have hi : UniqueDiffOn ℝ (Icc (-T) T) := uniqueDiffOn_Icc (by linarith)
  obtain ⟨w,hw,hw'⟩ := hF
  let u := fun s => sectionH hZ (σ*s)
  let v := fun s => σ • sectionD hZ (σ*s)
  let f := fun s => σ • w (σ*s)
  have hc : ContinuousOn (fun s => σ*s) (Icc 0 T) :=
    (continuous_const.mul continuous_id).continuousOn
  refine ⟨u,v,f,(sectionH_continuous hZ).comp hc (maps hσ),
    ((sectionD_continuous hZ hi).comp hc (maps hσ)).const_smul σ,
    (hw.continuousOn.comp hc (maps hσ)).const_smul σ,
    fun _ ht => signed_derivative hσ (sectionH_derivative hZ (maps hσ ht)),?_,?_,?_⟩
  · intro s hs
    have hm := maps hσ hs
    apply physical_equation c (Z := Z) (F := F) hs (fun j => sectionH_weak hZ j hm) _ _ (he _ hm)
    · exact (Lp.coeFn_smul σ _).trans ((sectionD_ae hZ hi hm).const_smul σ)
    · exact (Lp.coeFn_smul σ _).trans ((hw' _ hm).const_smul σ)
  · intro s hs
    rw [Lp.norm_def,eLpNorm_congr_ae (sectionH_ae hZ (maps hσ hs))]
  · intro s hs
    unfold f
    rw [norm_sign hσ,Lp.norm_def,eLpNorm_congr_ae (hw' _ (maps hσ hs))]

end Energy
end Curvature.Einstein.Iteration
