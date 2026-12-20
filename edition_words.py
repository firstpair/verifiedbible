"""Preserve the exact forms that distinguish an edition's name index.

Offsets in the reviewed file count Unicode code points. The Lean text
contains the word, the unmodified prefix and the intervening material.
"""
from collections import defaultdict
from functools import cache
import re

from canon import ROOT, quote


@cache
def forms():
    lines = (ROOT / 'Variants/Forms.tsv').read_text().splitlines()
    assert lines[0] == 'edition\tverse\tkey\toffset\tword'
    by_line = defaultdict(dict)
    for row in lines[1:]:
        lang, ref, key, pos, word = row.split('\t')
        assert lang in ('he','el','la','it','ru') and word and int(pos) >= 0
        assert re.fullmatch('[a-z0-9-]+',key) and key not in by_line[lang,ref]
        by_line[lang,ref][key] = (int(pos),word)
    return dict(by_line)


def render(lang, ref, text):
    if (lang,ref) not in forms():
        return quote(text)
    names = sorted((i,k,w) for k,(i,w) in forms()[lang,ref].items())
    opening = quote(text[:names[0][0]])
    parts = []
    for n,(i,k,w) in enumerate(names):
        end = i+len(w)
        following = names[n+1][0] if n+1 < len(names) else len(text)
        assert end <= following and text[i:end] == w, (lang,ref,k,w)
        assert not text[i-1:i].isalpha() and not text[end:end+1].isalpha()
        parts.append(f'(⟨{quote(w)}, some .«{k}»⟩, {quote(text[end:following])})')
    return f'⟨{opening}, [' + ', '.join(parts) + '], false⟩'
