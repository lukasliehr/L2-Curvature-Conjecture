import Curvature.FIO.Weights.Core
import Curvature.FIO.Gap

/-!
# Scalar radius products and annular tests

For Lemma 26.11 (`st:fd028-2:coercivity`), every product by the
unbounded radius is accompanied by its L² value. The symmetry
identity transfers this product to an annular test using only
the two specified radius products.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ComplexConjugate
noncomputable section

namespace Curvature.FIO.Coercivity
open Initial.Inversion (Band Dstar)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


abbrev r := Initial.Inversion.radius

def Radial (f g : Scalar) := ⇑g =ᵐ[volume] fun ξ => ‖ξ‖ • f ξ

theorem radial_core (f : Dstar) : Radial f.val (r f).val := Initial.Inversion.radius_ae f

namespace Radial
variable {f g u v : Scalar}

theorem unique (h : Radial f u) (h' : Radial f v) : u = v := Lp.ext (h.trans h'.symm)

theorem add (h : Radial f u) (k : Radial g v) : Radial (f+g) (u+v) := by
  filter_upwards [h,k,Lp.coeFn_add f g,Lp.coeFn_add u v] with ξ ha hb hc hd
  rw [hc,hd,Pi.add_apply,Pi.add_apply,ha,hb,smul_add]

theorem sub (h : Radial f u) (k : Radial g v) : Radial (f-g) (u-v) := by
  filter_upwards [h,k,Lp.coeFn_sub f g,Lp.coeFn_sub u v] with ξ ha hb hc hd
  rw [hc,hd,Pi.sub_apply,Pi.sub_apply,ha,hb,smul_sub]

theorem zero : Radial 0 0 := by
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure X)] with ξ he
  rw [he,Pi.zero_apply,smul_zero]

theorem sum {ι : Type*} [Fintype ι] {f g : ι → Scalar} (h : ∀ i, Radial (f i) (g i)) :
    Radial (∑ i, f i) (∑ i, g i) := by
  classical
  suffices ∀ s : Finset ι, Radial (∑ i ∈ s, f i) (∑ i ∈ s, g i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih

theorem inner (h : Radial f u) (k : Radial g v) : ⟪f,v⟫_ℂ = ⟪u,g⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h,k] with ξ ha hb
  rw [ha,hb,Complex.real_smul,Complex.real_smul,← smul_eq_mul,← smul_eq_mul,
    inner_smul_left,inner_smul_right]
  simp

end Radial

abbrev Supported (B : Band) := Gap.supported (volume : Measure X) B.shell

def localRadius (B : Band) : Gap.Multiplier (volume : Measure X) B.lo B.hi :=
  Gap.Multiplier.localize B.pos B.ordered B.closed.measurableSet measurable_norm
    (.of_forall fun _ h => h)

def onBand (B : Band) : Supported B →ₗ[ℂ] Dstar where
  toFun f := ⟨f.val,B,f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def bandRadius (B : Band) := (localRadius B).compress B.shell

theorem band_radial (B : Band) (f : Supported B) : Radial f.val (bandRadius B f).val := by
  simp only [Radial,Complex.real_smul]
  exact Gap.Multiplier.localize_ae B.pos B.ordered B.closed.measurableSet measurable_norm
    (.of_forall fun _ h => h) f

theorem onBand_radius (B : Band) (f : Supported B) :
    onBand B (bandRadius B f) = r (onBand B f) :=
  Subtype.ext ((band_radial B f).unique (radial_core (onBand B f)))

def localize (f : Dstar) : Supported (Initial.Inversion.band f) :=
  ⟨f.val,Initial.Inversion.supported f⟩

theorem localize_eq (f : Dstar) : onBand _ (localize f) = f := rfl

theorem annular_dense : DenseRange Dstar.subtype := by
  intro u
  refine closure_mono ?_ (Spectral.entry_dense u)
  rintro _ ⟨v,rfl⟩
  exact ⟨Initial.Inversion.S₀.value v,rfl⟩

end Curvature.FIO.Coercivity
