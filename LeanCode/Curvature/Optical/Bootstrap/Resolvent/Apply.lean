import Curvature.Optical.Bootstrap.Resolvent.Data
import Curvature.Optical.Bootstrap.Resolvent.Bulk
import Curvature.Optical.Bootstrap.Resolvent.Recovery
import Curvature.Optical.Bootstrap.Resolvent.Energy

/-!
# Resolving the weak first-order equation

In `st:fd112-2:resolvent` the real operator on the last datum is
fixed by the face. The coefficient of its input never enters the
estimate for the mixed error. All equalities are on the same
product classes.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Resolvent

open Sharp (X Cutoff slab)
open Sharp.Frame (ListSpace)
open Sharp.Euclidean (energy energy_finite_iff)
open Massive (Xq)
open Massive.EnergyProduct (restrict)
open Massive.FaceTraces.Inputs (grad)
open Massive.Besov (Bulk)
open Sobolev (Gradient HasWeakDeriv)
open Heat (Profiles)
open Heat.Parameter (Time)
attribute [local instance] InnerProductSpace.complexToReal

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {r : ℕ} {Z W : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {D : Massive.Block W} (S : Summand r Z D)

local notation "Iᵣ" => ListSpace r
local notation "Gᵣ" => Gradient 2 (ListSpace r)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

variable {A S} {F : PlaneEvent → ListSpace r} {z a b : PlaneEvent → Z}

def Input.known (H : Input A S F z a b) :=
  forcing A S.jmath S.iota (H.error_mem.toLp a) (H.field_mem.toLp F)

theorem Input.shifted (H : Input A S F z a b) {d : Slab s Z}
    (hd : ∀ᵐ x ∂slab s, S.contract (gradient A F x) = d x + a x + b x) :
    ⇑(S.jmath.compLpL 2 _ d + (joint s W).symm H.known + S.jmath.compLpL 2 _ (H.last.toLp b))
      =ᵐ[slab s] fun x => S.jmath (S.contract (gradient A F x)) +
        Complex.I • S.iota ((A.setting.n • F) x) := by
  refine (Lp.coeFn_add _ _).trans (((Lp.coeFn_add _ _).trans ((S.jmath.coeFn_compLpL d).add
    (forcing_ae A S.jmath S.iota (H.error_mem.toLp a) (H.field_mem.toLp F)))).add
      (S.jmath.coeFn_compLpL (H.last.toLp b)) |>.trans ?_)
  filter_upwards [hd,H.error_mem.coeFn_toLp,H.field_mem.coeFn_toLp,H.last.coeFn_toLp]
    with x hx ha hf hb
  simp only [Pi.add_apply,ha,hf,hb,hx,map_add,Pi.smul_apply']
  abel

def knownCost (K₀ : ℝ) (S : Summand r Z D) :=
  forcingCost K₀ S.jmath S.iota * (1 + Massive.Arrays.bulkCost 1)

omit [FiniteDimensional ℝ Z] in
theorem knownCost_nonneg (K₀ : ℝ) (S : Summand r Z D) : 0 ≤ knownCost K₀ S := by
  have ha := Massive.Arrays.one_le_bulkCost (show (0:ℝ) < 1 from zero_lt_one)
  exact mul_nonneg (forcingCost_nonneg _ _ _) (by positivity)

theorem Input.known_bound [FiniteDimensional ℂ W] (H : Input A S F z a b) :
    Xq C .two H.known ≤ ENNReal.ofReal (knownCost K₀ S) * (energy s F + mixed C s a) := by
  have he := forcing_Xq A S.jmath S.iota (H.error_mem.toLp a) (H.field_mem.toLp F)
  change _ ≤ _ * (mixed C s _ + mixed C s _) at he
  rw [mixed_toLp,mixed_toLp] at he
  have hn := zero_le_one.trans (Massive.Arrays.one_le_bulkCost (show (0:ℝ) < 1 from zero_lt_one))
  rw [knownCost,ENNReal.ofReal_mul (forcingCost_nonneg _ _ _),mul_assoc,
    ENNReal.ofReal_add zero_le_one hn,ENNReal.ofReal_one,add_mul,one_mul]
  exact he.trans (mul_le_mul_right (add_le_add le_add_self
    ((mixed_energy C A.duration H.field).trans (mul_le_mul_right le_self_add _))) _)

section Solution

variable (A S)
variable [FiniteDimensional ℂ W] [CompleteSpace W] {Y : Type} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {K L B : ℝ} {M : ∀ t, Massive.Graph.Models D (A.family.slice t) K}
    {J : W →ₗᵢ[ℝ] Y} {R : Bulk s W →L[ℂ] Bulk s (Gradient 2 W)}
    {ι : Type} [Fintype ι] {u v : ι → ℕ}
    (E : Massive.FaceTraces.Encoding W u v)
    {F : PlaneEvent → ListSpace r} {z a b : PlaneEvent → Z}

private theorem output_equation (hd : D.Clifford)
    (hR : Massive.Besov.Conclusion C A.family M L J R)
    (H : Input A S F z a b) {d : Slab s Z} {U err : Slab s (Gradient 2 W)}
    (he : ∀ᵐ x ∂slab s, S.contract (gradient A F x) = d x + a x + b x)
    (hu : slabR R (S.jmath.compLpL 2 _ d) = U + err) :
    gradient A F =ᵐ[slab s] fun x => S.pi.compLpL 2 _ U x +
      projected S.pi (joint s _ err + R H.known) x +
      bulkMap S.jmath S.pi R (H.last.toLp b) x := by
  have h := recover_class A S hd hR (A.setting.n_smooth.smul H.smooth) H.weighted_valid
    H.weighted_mem (H.shifted he)
  rw [projected_decomposition S.jmath S.pi R d (H.last.toLp b) H.known hu] at h
  exact h.symm.trans ((Lp.coeFn_add _ _).trans (((Lp.coeFn_add _ _).trans
    (EventuallyEq.rfl.add (projected_mem _ _).coeFn_toLp)).add EventuallyEq.rfl))

theorem operator (hR : Massive.Besov.Conclusion C A.family M L J R) (hL : 0 ≤ L)
    (hb : ‖S.pi‖ * L * ‖S.jmath‖ ≤ B) :
    Operator S C s B (bulkMap S.jmath S.pi R) := by
  refine ⟨(bulkMap_bound hR hL _ _).trans hb,fun b =>
    (bulkMap_fourier hR hL _ _ b).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hb) _),?_⟩
  intro b
  filter_upwards [bulkMap_ae S.jmath S.pi R b] with x hx
  intro i
  rw [hx]
  exact S.pi_valid _ _

def cost (K₀ : ℝ) (S : Summand r Z D) (E : Massive.FaceTraces.Encoding W u v) (B L : ℝ) :=
  max 1 (max (‖S.pi‖ * L * ‖S.jmath‖)
    (correctionCost (massiveCost K₀) E S.jmath S.pi B + L * knownCost K₀ S))

private theorem sum_bound {a l k : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hk : 0 ≤ k)
    (hb : a + l * k ≤ B) {x y w e g f : ℝ≥0∞}
    (he : e ≤ ENNReal.ofReal a * x) (hg : g ≤ ENNReal.ofReal k * (y+w))
    (hf : f ≤ e + ENNReal.ofReal l * g) :
    f ≤ ENNReal.ofReal B * (x+y+w) := by
  refine hf.trans ((add_le_add he (mul_le_mul_right hg _)).trans (le_trans ?_
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal hb) _)))
  rw [ENNReal.ofReal_add ha (mul_nonneg hl hk),ENNReal.ofReal_mul hl,add_mul,
    add_assoc x y w,mul_assoc (ENNReal.ofReal l)]
  exact add_le_add (mul_le_mul_right le_self_add _)
    (mul_le_mul_right (mul_le_mul_right le_add_self _) _)

theorem apply_inverse (hd : D.Clifford) (hL : 0 ≤ L)
    (hR : Massive.Besov.Conclusion C A.family M L J R)
    (hc : ∀ {f} (e : Massive.EnergySpace.Data A.family (E.bundle A.family) f),
      Massive.Correction.Solved E C R e B) {bnd : ℝ} (hb : cost K₀ S E B L ≤ bnd) :
    Decomposes A S bnd := by
  obtain ⟨hT,hk⟩ := max_le_iff.mp ((le_max_right _ _).trans hb)
  refine ⟨bulkMap S.jmath S.pi R,operator A S hR hL hT,?_⟩
  intro F z a b H
  obtain ⟨d,hd',he⟩ := H.derivative
  obtain ⟨y,U,err,hy,hw,hu,hm⟩ :=
    corrected C A.family E S.jmath S.pi R hc H.potential hd'
  have hn := knownCost_nonneg K₀ S
  refine ⟨S.pi ∘ y,projected S.pi (joint s _ err + R H.known),S.pi.compLpL 2 _ U,
    S.pi.continuous.comp_stronglyMeasurable hy,projected_borel _ _,
    fun x i => S.pi_valid _ i,fun x i => S.pi_valid _ i,hw,projected_mem _ _,
    output_equation A S hd hR H he hu,?_,?_⟩
  · exact (le_self_add.trans hm).trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right (mul_nonneg hL hn)).trans hk)) _)
  have hπ : ‖S.pi‖ₑ ≤ 1 := by rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr S.pi_le
  exact sum_bound (correctionCost_nonneg _ _ _ _ _) hL hn hk (le_add_self.trans hm)
    H.known_bound ((projected_slab_error_Xq hR S.pi err H.known).trans
      (mul_le_of_le_one_left zero_le hπ))

end Solution
end Curvature.Optical.Bootstrap.Resolvent
