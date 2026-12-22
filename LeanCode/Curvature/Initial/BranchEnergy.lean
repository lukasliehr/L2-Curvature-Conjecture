import Curvature.Initial.BranchEnergy.Lift

/-!
# One resolvent for a divergence source

Lemma `st:fd069-2:branch-energy` is `BranchEnergy.estimate`.
For a graph application it also suffices to check the three
coefficient bounds entry by entry with the very same threshold.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.BranchEnergy
open PlanarHeat (I)
open ForcedStrip.Norms (size)

variable {r σ : ℝ} {K dK : Matrix} {p q g : Scalar} {F dF : Vector}

theorem estimate_entries (hr : -1 ≤ r) (ht : r ≤ 2)
    (hp : Regular r p) (hq : TimeJet r p q) (sq : Smooth r q) (hg : Regular r g)
    (hf : ∀ i, Regular r (F i)) (hd : ∀ i, TimeJet r (F i) (dF i))
    (hw : ∀ i, Regular r (flux K p i))
    (sk : ∀ i j, Smooth r (K i j)) (sdk : ∀ i j, Smooth r (dK i j))
    (dt : ∀ i j, TimeJet r (K i j) (dK i j))
    (hp₀ : ∀ y, p (-2) y = 0) (hf₀ : ∀ i y, F i (-2) y = 0)
    (he : Classical r p q g F K) (hn : 0 ≤ σ) (hs : σ ≤ threshold)
    (hb : ∀ i j t, t ∈ I r → eLpNorm (K i j t) ⊤ volume ≤ ENNReal.ofReal σ)
    (hj : ∀ i j k t, t ∈ I r →
      size (1/2) (embed (spatial k (K i j t))) ≤ ENNReal.ofReal σ)
    (hv : ∀ i j t, t ∈ I r → eLpNorm (dK i j t) 4 volume ≤ ENNReal.ofReal σ) :
    energy r p q ≤ ENNReal.ofReal constant * source r F dF g := by
  obtain ⟨P,hP⟩ := hp
  obtain ⟨G,hG⟩ := hg
  choose V hV using hf
  choose W hW using hw
  exact estimate_paths hr ht hP hq sq hG hV hd hW sk (of_entries hn sk sdk dt hb hj hv) hs hp₀ hf₀ he

end Curvature.Initial.BranchEnergy
