import Curvature.Registration.Prefix.Induction.Prefix
import Curvature.Registration.Prefix.Induction.Terminal
import Curvature.Registration.Prefix.JetFlux
import Curvature.Registration.Prefix.Source
import Curvature.Registration.Prefix.Trace

/-!
# All the lower terms and the only top-order budget

The reference products use the actual terminal witness. The same
family appears in the lower estimates, in the source, and in the
terminal trace. No choice of a second family is required.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Prefix.Induction
open Sequence (ellTwo)
open Extension.Classical (Choices Setup)

universe u v w z a b k
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ Tlow : ℝ} {m j : ℕ}
    {V : Family.Witness.{u,v,w,z,a,b} s cStar Cext M}
    {A : NormalizedInput.{a,b} s cStar Cext M η}
    {B : Terminal.Bounds.{a,b,z,z,v,w} A}
    {P : Parameters V A B} {hK : 0 ≤ K} {hv : 0 < v₀}
    {X : PhysicalPrefix.{u,v,w,z} K v₀ Tlow η (P.r hK hv) m}
    {l t : X.W.J} {hlt : l < t} {ι : Type k} (Z : P.Registered hK hv X l t hlt ι)

def factors (P : Parameters V A B) (j : ℕ) (E : ℝ≥0∞) (he : E < ⊤) (init : ℝ) : Factors where
  energy := E
  source := Jets.sourceFactor.{u,v,w,z,a,b} V.F M P.ME (B.L j) B.C j
  flux := Jets.jetFluxFactor V.F P.ME j
  energy_finite := he
  source_finite := Jets.sourceFactor_lt_top ..
  flux_finite := Jets.jetFluxFactor_lt_top ..
  terminal := Jets.terminalFactor V.F P.ME j
  budget := budgetFactor V.F B.b j
  product := PhysicalPrefix.productFactor j
  trace := JetTrace.factor V.F M j * √V.F.N
  first := √(2*V.F.CE*V.F.N)
  initial := init

def earlier (j : ℕ) (σ : Stage) : Prop :=
  ∀ p : ℕ, 1 ≤ p → p < j → familySize Z p ≤ ENNReal.ofReal σ.C * X.Qₑ p

variable (σ : Stage) (hj : 1 ≤ j) (hm : j ≤ m)

theorem lower_sum (h : earlier Z j σ) :
    familySize Z (j-1) ≤ ENNReal.ofReal σ.C * X.Qₑ j := by
  by_cases hp : 1 ≤ j-1
  · exact (h _ hp (by omega)).trans (mul_le_mul_right (X.Qₑ_mono (by omega)) _)
  · rw [show j-1 = 0 by omega,familySize_zero]
    exact zero_le

include hj hm in
theorem lower (h : prior (P := P) X (j-1) σ) (hY : earlier Z j σ) :
    Lower j X.Qₑ (fun q i => (Z.family.I i).budget q) (fun q i => (Z.family.I i).Y q)
      (fun q i => (Z.family.I i).Gq q) (ENNReal.ofReal (PhysicalPrefix.productFactor j))
      (ENNReal.ofReal σ.C) (Jets.jetFluxFactor V.F P.ME j)
      (ENNReal.ofReal (budgetFactor V.F B.b j) * ENNReal.ofReal σ.C) := by
  have hh := Jets.setting Z hj
  refine ⟨product X hj hm,fun _ hp => X.Qₑ_mono hp,?_,?_,?_⟩
  · intro p hp hpj
    exact (ell_mono fun i => (Z.family.I i).Y_le_total hp le_rfl).trans (hY p hp hpj)
  · intro p hp hpj i
    exact budget_lower Z i σ h hp hpj hm
  · intro p hp hpj i
    exact hh.jet_flux i hp hpj.le

include hj in
theorem reference_term (i : ι) :
    (Z.family.I i).boxNorm (j-1) ≤
      Jets.sourceFactor.{u,v,w,z,a,b} V.F M P.ME (B.L j) B.C j *
        ((Z.family.I i).budget j * (Z.family.I i).Gq 0 +
        rest j (fun q i => (Z.family.I i).budget q) (fun q i => (Z.family.I i).Y q)
          (fun q i => (Z.family.I i).Gq q) i + (Z.family.I i).Y j) := by
  have hh := Jets.setting Z hj
  rcases hj.eq_or_lt with he|hu
  · subst j
    refine (hh.source_base B i).trans (mul_le_mul_right ?_ _)
    exact first_source (fun q i => (Z.family.I i).budget q) (fun q i => (Z.family.I i).Y q)
      (fun q i => (Z.family.I i).Gq q) i (ENNReal.ofReal_le_one.mpr P.eta_range.2)
  · refine (hh.source_step B i hu le_rfl).trans (mul_le_mul_right ?_ _)
    exact (split_source j hu (fun q i => (Z.family.I i).budget q)
      (fun q i => (Z.family.I i).Y q) (fun q i => (Z.family.I i).Gq q) i).trans_le le_self_add

include hj in
theorem incoming :
    ellTwo (fun i => (Z.family.I i).jetInput j) ≤
      ENNReal.ofReal (JetTrace.factor V.F M j * √V.F.N) * X.hₑ j l := by
  have hi := Z.family.jetInput_sum hj le_rfl
  rw [← mul_assoc,← ENNReal.ofReal_mul (JetTrace.factor_pos V.F M j).le,X.jetSize] at hi
  exact hi

include hj in
theorem outgoing :
    X.hₑ j t ≤ ENNReal.ofReal (Jets.terminalFactor V.F P.ME j) * familySize Z j := by
  have hi := (Jets.setting Z hj).terminal_bound
  rw [X.jetSize] at hi
  exact hi

end Curvature.Registration.Prefix.Induction
