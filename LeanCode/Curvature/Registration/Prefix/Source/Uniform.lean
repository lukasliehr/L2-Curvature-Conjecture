import Curvature.Registration.Prefix.Source.Array

/-!
# A uniform source bound through a fixed order

Lemma `jet:source`. The cost depends on the numerical choices in
the first three items of the jet setting and the through-order
constants of the last three. All estimates are in extended order.
No global physical Sobolev size is needed for this local argument.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Prefix.Source

open Extension.Classical (Choices Setup)
open Jets (Majorants Coefficients Atoms)

universe u v w z a b r

def constant (F : FamilyConstants) (ME : ℝ) (j : ℕ) (L C₀ C H : ℝ) :=
  max 1 (totalCost F ME j (expansions.{u,v,w,z,a,b} j L C₀ C).choose H).toReal

theorem constant_ge (F : FamilyConstants) (ME : ℝ) (j : ℕ) (L C₀ C H : ℝ) :
    1 ≤ constant.{u,v,w,z,a,b} F ME j L C₀ C H := le_max_left ..

variable {cfg : Choices} {s : Setup cfg} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow.{u,v,w,z} K v₀} {N : NormalizedInput.{a,b} s cStar Cext M η}
    {ι : Type*} {P : Family.Registered W F N.toSignedReference ι}
    {j : ℕ} {ηE ME : ℝ} (h : Jets.Setting N P j ηE ME) (i : ι)
    {D : ℕ → ℝ} {L C₀ C H : ℝ}
    (hD : Majorants j D (F.C' * η) L) (hc : Coefficients (P.I i) j D C₀ C)
    (ha : Atoms.{u,v,w,z,a,b,r} (P.I i) j D H)

include h hD hc ha

theorem uniform {n : ℕ} (hn : n < j) :
    (P.I i).boxNorm n ≤ ENNReal.ofReal (constant.{u,v,w,z,a,b} F ME j L C₀ C H) *
      pairs (P.I i) D n := by
  let e := expansions.{u,v,w,z,a,b} j L C₀ C
  let T : Tests N P i j ηE ME D e.choose H := ⟨h,e.choose_spec.2 (P.I i) D hD hc,ha⟩
  refine (T.array hn).trans (mul_le_mul_left ?_ _)
  exact (ENNReal.ofReal_toReal (totalCost_finite F ME j e.choose H).ne).symm.trans_le
    (ENNReal.ofReal_le_ofReal (le_max_right ..))

theorem base :
    let I := P.I i
    I.boxNorm 0 ≤ ENNReal.ofReal (constant.{u,v,w,z,a,b} F ME j L C₀ C H) *
      (ENNReal.ofReal (D 1) * I.Gq 0 + ENNReal.ofReal (F.C'*η) * I.Y 1) := by
  intro I
  have he := uniform h i hD hc ha (n := 0) h.positive
  rwa [pairs,if_pos rfl,term,hD.zero] at he

theorem step {p : ℕ} (hp : 2 ≤ p) (hj : p ≤ j) :
    let I := P.I i
    I.boxNorm (p-1) ≤ ENNReal.ofReal (constant.{u,v,w,z,a,b} F ME j L C₀ C H) *
      (∑ q ∈ Finset.range (p-1), (ENNReal.ofReal (D ((p-1-q)+1)) * I.Gq q +
        ENNReal.ofReal (D (p-1-q)) * I.Y (q+1))) := by
  intro I
  have he := uniform h i hD hc ha (n := p-1) (by omega)
  rwa [pairs,if_neg (by omega)] at he

end Curvature.Registration.Prefix.Source
