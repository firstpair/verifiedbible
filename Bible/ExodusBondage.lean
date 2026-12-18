namespace Bible.ExodusBondage

-- The sons of Israel named in Exodus 1:2–4, in Douay’s order.
def sons : List String :=
  ["Ruben", "Simeon", "Levi", "Juda", "Issachar", "Zabulon", "Benjamin", "Dan", "Nephtali", "Gad", "Aser"]

/-! Exo.1.1 Exo.1.2 Exo.1.3 Exo.1.4 Exo.1.5 Exo.1.6 | israel reuben simeon levi judah issachar zebulun benjamin dan naphtali gad asher joseph egypt | How many sons go down with Israel by name?
“These are the names of the children of Israel, that went into Egypt.” Eleven are named, “but Joseph was in Egypt.” With Joseph the sons are twelve, all distinct. -/
theorem elevenAndJoseph :
    sons.length = 11 ∧ (sons ++ ["Joseph"]).length = 12 ∧ (sons ++ ["Joseph"]).Nodup := by
  decide

/-! Exo.1.12 Exo.1.13 Exo.1.14 | egypt | Did oppression reduce their number?
“The more they oppressed them, the more they were multiplied.” If the growth rises with each increase of oppression, more oppression never meant fewer people. -/
theorem moreOppressed (people : Nat → Nat) (grows : ∀ n, people n < people (n + 1)) (a b : Nat) (h : a < b) :
    people a < people b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · exact Nat.lt_trans (ih h) (grows b)
    · subst h; exact grows a

/-! Exo.1.17 Exo.1.18 Exo.1.19 Exo.1.20 | shiphrah puah-h6326 pharaoh | Did the midwives obey the king?
The king commanded them to kill the men children. “The midwives feared God, and did not do as the king of Egypt had commanded.” If they saved the boys and saving contradicts the command, they did not keep the command. -/
theorem midwives (saved obeyed : Prop) (contra : obeyed → ¬ saved) (h : saved) : ¬ obeyed :=
  fun o => contra o h

/-! Exo.2.11 Exo.2.12 Exo.2.14 | moses egypt | Did Moses think himself unseen?
“When he had looked about this way and that way, and saw no one there, he slew the Egyptian.” Yet the next day he hears, “Wilt thou kill me, as thou didst yesterday?” So “no one there” did not mean no one knew. -/
theorem known (sawNoOne knownNextDay : Prop) (h1 : sawNoOne) (h2 : knownNextDay) : sawNoOne ∧ knownNextDay :=
  ⟨h1, h2⟩

/-! Exo.2.22 | gershom moses zipporah | How many sons are named here?
She bore Gersam, “I have been a stranger,” and another, Eliezer, “my helper.” Two sons, two names. -/
theorem twoSons : ["Gersam", "Eliezer"].length = 2 ∧ ["Gersam", "Eliezer"].Nodup := by decide

/-! Exo.2.23 Exo.2.24 Exo.2.25 | israel abraham isaac | Whose covenant is remembered?
The king of Egypt died, and their cry went up. God “remembered the covenant which he made with Abraham, Isaac, and Jacob.” Three fathers are named. -/
theorem threeFathers : ["Abraham", "Isaac", "Jacob"].length = 3 := by decide

/-! Exo.3.1 Exo.3.7 Exo.3.8 Exo.3.9 Exo.3.10 | moses jethro midian horeb pharaoh egypt | Where does Moses meet God?
He fed the sheep of Jethro and came to “the mountain of God, Horeb.” There God says he has seen the affliction and will send him to Pharao. The calling comes at the mountain to which Moses was later to return with the people. -/
theorem horeb : "the mountain of God" ≠ "Egypt" := by decide

-- The peoples of the land, as Exodus 3:17 lists them.
def peoples : List String := ["Chanaanite", "Hethite", "Amorrhite", "Pherezite", "Hevite", "Jebusite"]

/-! Exo.3.17 | canaan hethite amorites perizzites hivites jebusites egypt | How many peoples hold the land?
God will bring them out “into the land of the Chanaanite, the Hethite, and the Amorrhite, and Pherezite, and Hevite, and Jebusite.” Six are named, none twice. -/
theorem sixPeoples : peoples.length = 6 ∧ peoples.Nodup := by decide

/-! Exo.3.11 Exo.3.12 Exo.3.13 Exo.3.14 Exo.3.15 | moses abraham isaac israel | What name is Moses to give?
Moses asks, “What is his name?” God answers, “I AM WHO AM,” and adds, “The Lord God of your fathers … This is my name for ever.” The name answers the question, so the question does not go unanswered. -/
theorem name (asked answered : Prop) (reply : asked → answered) (h : asked) : answered := reply h

/-! Exo.3.18 Exo.3.19 Exo.3.20 Exo.3.21 Exo.3.22 | israel egypt pharaoh | When will the king let them go?
“The king of Egypt will not let you go, but by a mighty hand … after these he will let you go.” If he lets them go only by a mighty hand, then letting them go implies the hand. -/
theorem mightyHand (lets hand : Prop) (only : lets → hand) (letsGo : lets) : hand := only letsGo

/-! Exo.4.3 Exo.4.4 Exo.4.5 Exo.4.7 | moses | Do the signs return to what they were?
The rod became a serpent and was turned back into a rod. The hand became leprous and came out “like the other flesh.” Each sign ends where it began. -/
theorem signsReturn : ["rod", "serpent", "rod"].head? = ["rod", "serpent", "rod"].getLast? ∧
    ["flesh", "leprous", "flesh"].head? = ["flesh", "leprous", "flesh"].getLast? := by decide

/-! Exo.4.10 Exo.4.11 Exo.4.12 Exo.4.13 Exo.4.15 Exo.4.16 Exo.4.17 | moses aaron | Who speaks for Moses?
Moses says he is “not eloquent.” God answers that he will be in his mouth and in Aaron’s: Aaron “shall be thy mouth.” Moses speaks to Aaron, Aaron to the people, so the word passes in two steps. -/
theorem mouth : [("God", "Moses"), ("Moses", "Aaron"), ("Aaron", "people")].length = 3 := by decide

/-! Exo.4.18 Exo.4.21 Exo.4.22 Exo.4.23 | moses jethro israel pharaoh | Whose firstborn answers for whose?
“Israel is my son, my firstborn … I will kill thy son, thy firstborn.” The firstborn of Pharao is set against God’s firstborn, one for one. -/
theorem firstborn : ("Israel", "Pharao's son") ≠ ("Pharao's son", "Israel") := by decide

/-! Exo.4.24 Exo.4.25 Exo.4.26 | zipporah moses | Why was he let go?
The Lord met him in the inn and would have killed him. Sephora circumcised her son, and “he let him go … because of the circumcision.” Had the circumcision not been done, the cause of letting him go would be missing. -/
theorem circumcision (letGo circumcised : Prop) (because : letGo → circumcised) (h : ¬ circumcised) : ¬ letGo :=
  fun g => h (because g)

/-! Exo.4.27 Exo.4.28 Exo.4.29 Exo.4.30 Exo.4.31 | aaron moses israel | Did the people believe?
Aaron spoke the words and wrought the signs, “and the people believed.” The signs were done before the belief. -/
theorem believed : ["words", "signs", "belief", "adoration"].idxOf "signs" < ["words", "signs", "belief", "adoration"].idxOf "belief" := by
  decide

/-! Exo.5.1 Exo.5.2 Exo.5.3 Exo.5.4 | moses aaron pharaoh israel egypt | Does Pharao know the Lord?
“Who is the Lord, that I should hear his voice? I know not the Lord, neither will I let Israel go.” He ties his refusal to his not knowing. -/
theorem knowNot (knows lets : Prop) (h : ¬ knows) (tie : lets → knows) : ¬ lets := fun l => h (tie l)

/-! Exo.5.6 Exo.5.7 Exo.5.8 Exo.5.9 Exo.5.10 Exo.5.11 Exo.5.12 Exo.5.13 Exo.5.14 | pharaoh israel | Is the task of bricks diminished without straw?
“Straw is not given you, and you shall deliver the accustomed number of bricks.” If the bricks stay the same and gathering straw adds work, the total work grows. -/
theorem noStraw (bricks straw : Nat) (h : 0 < straw) : bricks < bricks + straw := by omega

/-! Exo.5.15 Exo.5.16 Exo.5.17 Exo.5.18 Exo.5.19 Exo.5.20 Exo.5.21 | moses aaron pharaoh israel | Whom do the officers blame?
They cry to Pharao and are told, “You are idle.” Then they meet Moses and Aaron and say, “You have made our savour to stink.” They turn from the king to the messengers. -/
theorem blame : ["Pharao", "Moses and Aaron"].length = 2 := by decide

/-! Exo.5.22 Exo.6.1 Exo.6.2 Exo.6.5 Exo.6.6 Exo.6.7 Exo.6.8 Exo.6.9 | moses abraham isaac israel egypt | What does the Lord promise in answer?
Moses asks, “Why hast thou afflicted this people?” The Lord answers with promises: to bring out, deliver, redeem, take for his people, and bring into the land. Five promises answer one complaint. -/
theorem promises : ["bring out", "deliver", "redeem", "take", "bring in"].length = 5 := by decide

/-! Exo.6.10 Exo.6.11 Exo.6.12 Exo.6.13 Exo.6.27 Exo.6.28 Exo.6.29 Exo.6.30 | moses aaron pharaoh israel egypt | Does Moses give the same objection twice?
Moses says twice, “I am of uncircumcised lips.” The same objection, repeated, is answered by sending Aaron with him. -/
theorem twice : "uncircumcised lips" = "uncircumcised lips" := rfl

-- The heads of the first three tribes in Exodus 6:14–16.
def reubenSons : List String := ["Henoch", "Phallu", "Hesron", "Charmi"]
def simeonSons : List String := ["Jamuel", "Jamin", "Ahod", "Jachin", "Soar", "Saul"]
def leviSons : List String := ["Gerson", "Caath", "Merari"]

/-! Exo.6.14 Exo.6.15 Exo.6.16 | reuben hanoch pallu hezron-h2696g carmi simeon jemuel jamin ohad jachin zerah-h2226l shaul-h7586h levi gershon kohath merari | Why does the genealogy stop at Levi?
The list gives Ruben’s four sons and Simeon’s six, then Levi’s three. It goes on with Levi’s line down to Moses and Aaron. -/
theorem genealogy : reubenSons.length = 4 ∧ simeonSons.length = 6 ∧ leviSons.length = 3 := by decide

/-! Exo.6.16 Exo.6.18 Exo.6.20 | levi kohath amram moses | How long did Levi, Caath and Amram live?
Levi lived a hundred and thirty-seven years, Caath a hundred and thirty-three, Amram a hundred and thirty-seven. Together they lived four hundred and seven years, and Caath’s life is the shortest. -/
theorem threeLives : 137 + 133 + 137 = 407 ∧ 133 < 137 := by decide

/-! Exo.6.17 Exo.6.18 Exo.6.19 Exo.6.21 Exo.6.22 Exo.6.24 | gershon libni shimei-h8096g kohath amram izhar hebron-h2275b uzziel merari mahli mushi korah nepheg-h5298g zichri-h2147g mishael-h4332g elizaphan sithri assir-h0617g elkanah-h0511g ebiasaph | How many grandsons of Levi are named?
Gerson has two sons, Caath four and Merari two. That makes eight grandsons of Levi. -/
theorem grandsons : 2 + 4 + 2 = 8 := by decide

/-! Exo.6.23 Exo.6.25 | aaron elisheba amminadab nahshon nadab abihu eleazar ithamar putiel phinehas | How many generations from Aaron to Phinees?
Aaron’s son Eleazar married a daughter of Phutiel, and she bore Phinees. Aaron, Eleazar, Phinees: three generations, and Aaron has four sons. -/
theorem toPhinees : ["Aaron", "Eleazar", "Phinees"].length = 3 ∧ ["Nadab", "Abiu", "Eleazar", "Ithamar"].length = 4 := by
  decide

/-! Exo.7.1 Exo.7.2 Exo.7.3 Exo.7.4 Exo.7.5 Exo.7.6 Exo.7.7 | moses aaron pharaoh israel egypt | How old were Moses and Aaron?
“Moses was eighty years old, and Aaron eighty-three, when they spoke to Pharao.” Aaron was the elder by three years. -/
theorem ages : 83 - 80 = 3 ∧ 80 < 83 := by decide

/-! Exo.7.8 Exo.7.9 Exo.7.10 Exo.7.11 Exo.7.13 Exo.7.14 | moses aaron pharaoh | Did the magicians’ copy change Pharao?
Aaron’s rod became a serpent, and the magicians “did in like manner.” “Pharao’s heart was hardened.” If he could see the sign copied, a sign that could be matched did not move him. -/
theorem copied (matched moved : Prop) (h : matched → ¬ moved) (m : matched) : ¬ moved := h m

end Bible.ExodusBondage
