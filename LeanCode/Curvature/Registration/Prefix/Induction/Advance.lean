import Curvature.Registration.Prefix.Induction.Window
import Curvature.Registration.Prefix.JetEnergy

/-!
# Propagating one derivative order and recovering the family bound

All lower-order conclusions are applied to the same prefix. For
the step between two times, use a family supplied by registration.
Once this gives a global bound, reapply the local estimate to every
registered family of the prescribed width, of any index universe.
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

def rates (P : Parameters V A B) (j : ℕ) (init : ℝ) :=
  factors P j (Jets.energyFactor V.F M P.ME j)
    (Jets.energyFactor_lt_top V.F M P.ME j) init

def span (P : Parameters V A B) (hK : 0 ≤ K) (hv : 0 < v₀) := P.c₁ * P.r hK hv

theorem span_pos (P : Parameters V A B) (hK : 0 ≤ K) (hv : 0 < v₀) : 0 < span P hK hv :=
  mul_pos P.c₁_pos (P.r_pos hK hv)

theorem energy (hj : 1 ≤ j) :
    energyEstimate Z j (Jets.energyFactor V.F M P.ME j) := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  exact fun i => (Jets.setting Z hj).energy_bound i le_rfl

def families (P : Parameters V A B) (hK : 0 ≤ K) (hv : 0 < v₀)
    (X : PhysicalPrefix.{u,v,w,z} K v₀ Tlow η (P.r hK hv) m) (q : ℕ) (σ : Stage) : Prop :=
  ∀ {l t : X.W.J} {hlt : l < t} {ι : Type k} (Z : P.Registered hK hv X l t hlt ι),
    t.val - l.val ≤ span P hK hv * σ.τ → earlier Z (q+1) σ

variable (init : ℝ) (σ : Stage) (hj : 1 ≤ j) (hm : j ≤ m) (hs : σ.τ ≤ P.τg)
    (h : prior (P := P) X (j-1) σ)

include hs in
theorem duration (η' : ℝ) (j : ℕ) (hη' : 0 < η') :
    (rates P j init).τ j σ η' ∈ Ioc (0:ℝ) P.τg :=
  ⟨(rates P j init).τ_pos j σ η' hη',((rates P j init).τ_le j σ η').trans hs⟩

include hj hm hs h in
theorem propagate_order
    (hY : families.{u,v,w,z,a,b,z} P hK hv X (j-1) σ)
    (hi : X.h j X.start ≤ init * X.Q j) :
    ∀ q : X.W.J, X.h j q ≤
      (rates P j init).globalFactor j σ η (span P hK hv) Tlow * X.Q j := by
  let f := rates P j init
  have ht := duration (P := P) init σ hs η j P.size.1
  have hd := mul_pos (span_pos P hK hv) ht.1
  refine propagate hd (f.U_ge j σ) (le_max_left 1 init) (X.Q_nonneg j)
    X.W.J.connected X.W.J.zero (fun _ hx => X.W.J.nonneg hx)
    (fun _ hx => (X.interval.subset hx).2.trans X.time) (X.h j)
    (hi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (X.Q_nonneg j))) ?_
  intro l t hlt hgap
  obtain ⟨hshort,hℓ⟩ := P.subwindow hK hv ⟨sub_pos.mpr hlt,hgap⟩ ht
  obtain ⟨Q,⟨Z⟩⟩ := P.family hK hv X l t hlt hshort.2
  have hy : earlier Z j σ := by
    have hu := hY Z (hgap.trans (mul_le_mul_of_nonneg_left (f.τ_le j σ η) (span_pos P hK hv).le))
    rwa [Nat.sub_add_cancel hj] at hu
  have hw : thickness Z ≤ f.τ j σ η := by
    rw [thickness,X.intervalWindow_length]
    exact hℓ
  exact one_step Z (Jets.energyFactor_lt_top _ _ _ _) init σ hj hm
    (hs.trans P.τg_range.2) h hy (energy Z hj) hw

include hj hm hs h in
theorem propagate_families
    (hY : families.{u,v,w,z,a,b,k} P hK hv X (j-1) σ)
    (hu : ∀ q : X.W.J, X.h j q ≤
      (rates P j init).globalFactor j σ η (span P hK hv) Tlow * X.Q j) :
    families.{u,v,w,z,a,b,k} P hK hv X j
      ((rates P j init).advance j σ η (span P hK hv) Tlow P.size.1) := by
  let f := rates P j init
  intro l t hlt ι Z hgap
  have hy : earlier Z j σ := by
    have hs' := hY Z (hgap.trans (mul_le_mul_of_nonneg_left (f.τ_le j σ η) (span_pos P hK hv).le))
    rwa [Nat.sub_add_cancel hj] at hs'
  intro p hp hpj
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hpj) with rfl|hpj'
  · have hw : thickness Z ≤ f.τ p σ η :=
      short_length (X := X) (hlt := hlt) (duration init σ hs _ p P.size.1) hgap
    exact family_step Z (Jets.energyFactor_lt_top _ _ _ _) init σ hj hm
      (hs.trans P.τg_range.2) h hy (energy Z hj) hw _ hu
  · exact (hy p hp hpj').trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (f.C_le _ _ _ _ _ _)) _)

end Curvature.Registration.Prefix.Induction
